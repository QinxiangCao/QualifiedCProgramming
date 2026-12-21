import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P096_1436F_sum_over_subsets_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def powmod_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 998244353)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 100000000000000)) ,
  ((( &( "r" ) )) # Int64 |->_)
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 998244353)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 100000000000000)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ ((b ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def powmod_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 998244353)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 100000000000000)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def powmod_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 998244353)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 100000000000000)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> ((Z.rem b 998244353)))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def powmod_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) < (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> ((Z.rem b 998244353)))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (((Z.rem b 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem b 998244353) + 998244353)) ”

noncomputable def powmod_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) < (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  ((( &( "r" ) )) # Int64 |-> (1))
  ** ((( &( "b" ) )) # Int64 |-> ((Z.rem b 998244353)))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def powmod_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= 100000000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 < 998244353)) (PreH5 : ((0 : Int) <= r)) (PreH6 : (r < 998244353)) (PreH7 : (PowmodState b e b_2 e_2 r)) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def powmod_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (((r * b_2) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def powmod_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((r * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r * b_2)) ”

noncomputable def powmod_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def powmod_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 998244353)))
|--
  “ (((b_2 * b_2) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def powmod_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 998244353)))
|--
  “ ((b_2 * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b_2 * b_2)) ”

noncomputable def powmod_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 998244353)))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def powmod_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (((b_2 * b_2) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def powmod_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((b_2 * b_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b_2 * b_2)) ”

noncomputable def powmod_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def powmod_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 998244353)))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 998244353)))
|--
  “ ((0 : Int) <= e_2) ” &&
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def powmod_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 998244353)))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * b_2) 998244353)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 998244353)))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((0 : Int) <= e_2) ” &&
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def powmod_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "b" ) )) # Int64 |-> ((Z.rem (b_2 * b_2) 998244353)))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) < (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= e) ” &&
  “ (e <= 100000000000000) ” &&
  “ ((0 : Int) <= ((Z.rem b 998244353) + 998244353)) ” &&
  “ (((Z.rem b 998244353) + 998244353) < 998244353) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < 998244353) ” &&
  “ (PowmodState b e ((Z.rem b 998244353) + 998244353) e 1) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) < (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  TT && emp 
|--
  “ (PowmodState b e ((Z.rem b 998244353) + 998244353) e 1) ” &&
  “ ((0 : Int) <= ((Z.rem b 998244353) + 998244353)) ”
  &&  emp
)

noncomputable def powmod_entail_wit_1_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) < (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  (PowmodState b e ((Z.rem b 998244353) + 998244353) e 1)

noncomputable def powmod_entail_wit_1_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) < (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  ((0 : Int) <= ((Z.rem b 998244353) + 998244353))

noncomputable def powmod_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) >= (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= e) ” &&
  “ (e <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.rem b 998244353)) ” &&
  “ ((Z.rem b 998244353) < 998244353) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < 998244353) ” &&
  “ (PowmodState b e (Z.rem b 998244353) e 1) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) >= (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  TT && emp 
|--
  “ (PowmodState b e (Z.rem b 998244353) e 1) ” &&
  “ ((Z.rem b 998244353) < 998244353) ”
  &&  emp
)

noncomputable def powmod_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) >= (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  (PowmodState b e (Z.rem b 998244353) e 1)

noncomputable def powmod_entail_wit_1_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) ,
forall (PreH1 : ((Z.rem b 998244353) >= (0 : Int))) (PreH2 : ((0 : Int) <= b)) (PreH3 : (b < 998244353)) (PreH4 : ((0 : Int) <= e)) (PreH5 : (e <= 100000000000000)) ,
  ((Z.rem b 998244353) < 998244353)

noncomputable def powmod_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353)) ” &&
  “ ((Z.rem (b_2 * b_2) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem (r * b_2) 998244353)) ” &&
  “ ((Z.rem (r * b_2) 998244353) < 998244353) ” &&
  “ (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) (Z.rem (r * b_2) 998244353)) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) (Z.rem (r * b_2) 998244353)) ” &&
  “ ((Z.rem (r * b_2) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem (r * b_2) 998244353)) ” &&
  “ ((Z.rem (b_2 * b_2) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353)) ” &&
  “ ((Z.shiftr e_2 1) <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ”
  &&  emp
)

noncomputable def powmod_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) (Z.rem (r * b_2) 998244353))

noncomputable def powmod_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (r * b_2) 998244353) < 998244353)

noncomputable def powmod_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (r * b_2) 998244353))

noncomputable def powmod_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (b_2 * b_2) 998244353) < 998244353)

noncomputable def powmod_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353))

noncomputable def powmod_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr e_2 1) <= 100000000000000)

noncomputable def powmod_entail_wit_2_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def powmod_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353)) ” &&
  “ ((Z.rem (b_2 * b_2) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 998244353) ” &&
  “ (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) r) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) r) ” &&
  “ ((Z.rem (b_2 * b_2) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353)) ” &&
  “ ((Z.shiftr e_2 1) <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ”
  &&  emp
)

noncomputable def powmod_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) r)

noncomputable def powmod_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.rem (b_2 * b_2) 998244353) < 998244353)

noncomputable def powmod_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353))

noncomputable def powmod_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.shiftr e_2 1) <= 100000000000000)

noncomputable def powmod_entail_wit_2_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) (PreH9 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def powmod_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) ,
  TT && emp 
|--
  “ (r = (pow_mod (b) (e))) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 998244353) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) ,
  TT && emp 
|--
  “ (r = (pow_mod (b) (e))) ”
  &&  emp
)

noncomputable def powmod_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (b : Int) (e : Int) (e_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= 100000000000000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 < 998244353)) (PreH6 : ((0 : Int) <= r)) (PreH7 : (r < 998244353)) (PreH8 : (PowmodState b e b_2 e_2 r)) ,
  (r = (pow_mod (b) (e)))

noncomputable def pool_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000000000000)) (PreH3 : ((0 : Int) <= S)) (PreH4 : (S < 998244353)) (PreH5 : ((0 : Int) <= S2)) (PreH6 : (S2 < 998244353)) ,
  ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pool_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k < 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pool_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((((Z.rem ((S * S) - S2) 998244353) + 998244353) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((S * S) - S2) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((S * S) - S2) 998244353) + 998244353)) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((S * S) - S2) 998244353) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((S * S) - S2) 998244353) + 998244353)) ”
)

noncomputable def pool_sum_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((S * S) - S2) 998244353) + 998244353) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((S * S) - S2) 998244353) + 998244353)) ”

noncomputable def pool_sum_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((((S * S) - S2) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((S * S) - S2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((S * S) - S2)) ”

noncomputable def pool_sum_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((S * S) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (S * S)) ”

noncomputable def pool_sum_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "cross" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "p2" ) )) # Int64 |->_)
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((k - 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - 2)) ”

noncomputable def pool_sum_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "p2" ) )) # Int64 |->_)
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pool_sum_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((( &( "p2" ) )) # Int64 |->_)
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pool_sum_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))) ”
)

noncomputable def pool_sum_safety_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))) ”

noncomputable def pool_sum_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((k - 1) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((k - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - 1)) ”

noncomputable def pool_sum_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((((Z.rem S2 998244353) * retval) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem S2 998244353) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem S2 998244353) * retval)) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem S2 998244353) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem S2 998244353) * retval)) ”
)

noncomputable def pool_sum_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem S2 998244353) * retval) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= ((Z.rem S2 998244353) * retval)) ”

noncomputable def pool_sum_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((S2 ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pool_sum_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pow_mod (2) ((k - 2))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (k >= 2)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 100000000000000)) (PreH7 : ((0 : Int) <= S)) (PreH8 : (S < 998244353)) (PreH9 : ((0 : Int) <= S2)) (PreH10 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def pool_sum_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((retval + (retval_2 * (Z.rem (k - 2) 998244353))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((retval + (retval_2 * (Z.rem (k - 2) 998244353))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval + (retval_2 * (Z.rem (k - 2) 998244353)))) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((retval + (retval_2 * (Z.rem (k - 2) 998244353))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval + (retval_2 * (Z.rem (k - 2) 998244353)))) ”
)

noncomputable def pool_sum_safety_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((retval + (retval_2 * (Z.rem (k - 2) 998244353))) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= (retval + (retval_2 * (Z.rem (k - 2) 998244353)))) ”

noncomputable def pool_sum_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((retval_2 * (Z.rem (k - 2) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval_2 * (Z.rem (k - 2) 998244353))) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((retval_2 * (Z.rem (k - 2) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval_2 * (Z.rem (k - 2) 998244353))) ”
)

noncomputable def pool_sum_safety_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((retval_2 * (Z.rem (k - 2) 998244353)) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_29_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= (retval_2 * (Z.rem (k - 2) 998244353))) ”

noncomputable def pool_sum_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((k - 2) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((k - 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - 2)) ”

noncomputable def pool_sum_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k >= 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((k - 3) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - 3)) ”

noncomputable def pool_sum_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k >= 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pool_sum_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k >= 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def pool_sum_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def pool_sum_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))) ”
)

noncomputable def pool_sum_safety_wit_39_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_39_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))) ”

noncomputable def pool_sum_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) ”
)

noncomputable def pool_sum_safety_wit_40_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_40_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) ”

noncomputable def pool_sum_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> ((Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def pool_sum_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval))) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval))) ”
)

noncomputable def pool_sum_safety_wit_43_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_43_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval))) ”

noncomputable def pool_sum_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) ”
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) ”
)

noncomputable def pool_sum_safety_wit_44_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval) <= 9223372036854775807) ”

noncomputable def pool_sum_safety_wit_44_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) ”

noncomputable def pool_sum_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((( &( "second" ) )) # Int64 |-> (retval))
  ** ((( &( "total" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353)))
  ** ((( &( "p2" ) )) # Int64 |-> (retval))
  ** ((( &( "cross" ) )) # Int64 |-> ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def pool_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) = (pool_closed_form (k) (S) (S2))) ” &&
  “ ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353)) ” &&
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) < 998244353) ”
  &&  emp
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353)) ” &&
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) = (pool_closed_form (k) (S) (S2))) ”
  &&  emp
)

noncomputable def pool_sum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) < 998244353)

noncomputable def pool_sum_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353))

noncomputable def pool_sum_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (pow_mod (2) ((k - 3))))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < 998244353)) (PreH4 : (k >= 3)) (PreH5 : (retval = (pow_mod (2) ((k - 2))))) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval < 998244353)) (PreH8 : (k >= 2)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 100000000000000)) (PreH11 : ((0 : Int) <= S)) (PreH12 : (S < 998244353)) (PreH13 : ((0 : Int) <= S2)) (PreH14 : (S2 < 998244353)) ,
  ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) = (pool_closed_form (k) (S) (S2)))

noncomputable def pool_sum_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) = (pool_closed_form (k) (S) (S2))) ” &&
  “ ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353)) ” &&
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) < 998244353) ”
  &&  emp
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353)) ” &&
  “ ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) = (pool_closed_form (k) (S) (S2))) ”
  &&  emp
)

noncomputable def pool_sum_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) < 998244353)

noncomputable def pool_sum_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353))

noncomputable def pool_sum_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k < 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) = (pool_closed_form (k) (S) (S2)))

noncomputable def pool_sum_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k < 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((0 : Int) = (pool_closed_form (k) (S) (S2))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 998244353) ”
  &&  emp
) ∨
(
forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k < 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((0 : Int) = (pool_closed_form (k) (S) (S2))) ”
  &&  emp
)

noncomputable def pool_sum_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k < 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  ((0 : Int) = (pool_closed_form (k) (S) (S2)))

noncomputable def pool_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (k >= 2)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 100000000000000)) (PreH4 : ((0 : Int) <= S)) (PreH5 : (S < 998244353)) (PreH6 : ((0 : Int) <= S2)) (PreH7 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((0 : Int) <= 2) ” &&
  “ (2 < 998244353) ” &&
  “ ((0 : Int) <= (k - 2)) ” &&
  “ ((k - 2) <= 100000000000000) ” &&
  “ (k >= 2) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ”
  &&  emp

noncomputable def pool_sum_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (k >= 3)) (PreH2 : (retval = (pow_mod (2) ((k - 2))))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < 998244353)) (PreH5 : (k >= 2)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 100000000000000)) (PreH8 : ((0 : Int) <= S)) (PreH9 : (S < 998244353)) (PreH10 : ((0 : Int) <= S2)) (PreH11 : (S2 < 998244353)) ,
  TT && emp 
|--
  “ ((0 : Int) <= 2) ” &&
  “ (2 < 998244353) ” &&
  “ ((0 : Int) <= (k - 3)) ” &&
  “ ((k - 3) <= 100000000000000) ” &&
  “ (k >= 3) ” &&
  “ (retval = (pow_mod (2) ((k - 2)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 998244353) ” &&
  “ (k >= 2) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ”
  &&  emp

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (Pre vals freq)) (PreH2 : (1 <= ((@Zlength Int) (vals)))) (PreH3 : (((@Zlength Int) (vals)) <= 100000)) (PreH4 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH7 : (maxv = (maximum_value (vals)))) (PreH8 : (1 <= maxv)) (PreH9 : (maxv <= 100000)) (PreH10 : ((0 : Int) <= d)) (PreH11 : (d <= maxv)) (PreH12 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH13 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH14 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH15 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH16 : (AnsExactPrefix vals freq maxv anslist d)) ,
  ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d >= 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  ((( &( "S2" ) )) # Int64 |->_)
  ** ((( &( "S" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "k" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d >= 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  ((( &( "S" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d >= 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  ((( &( "k" ) )) # Int64 |->_)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((k + (Znth v cnts (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k + (Znth v cnts (0 : Int)))) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> ((k + (Znth v cnts (0 : Int)))))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (((S + (Znth v sums (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> ((k + (Znth v cnts (0 : Int)))))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((S + (Znth v sums (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (S + (Znth v sums (0 : Int)))) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> ((k + (Znth v cnts (0 : Int)))))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> ((k + (Znth v cnts (0 : Int)))))
  ** ((( &( "S" ) )) # Int64 |-> ((Z.rem (S + (Znth v sums (0 : Int))) 998244353)))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (((S2 + (Znth v squares (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> ((k + (Znth v cnts (0 : Int)))))
  ** ((( &( "S" ) )) # Int64 |-> ((Z.rem (S + (Znth v sums (0 : Int))) 998244353)))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((S2 + (Znth v squares (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (S2 + (Znth v squares (0 : Int)))) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> ((k + (Znth v cnts (0 : Int)))))
  ** ((( &( "S" ) )) # Int64 |-> ((Z.rem (S + (Znth v sums (0 : Int))) 998244353)))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "k" ) )) # Int64 |-> ((k + (Znth v cnts (0 : Int)))))
  ** ((( &( "S" ) )) # Int64 |-> ((Z.rem (S + (Znth v sums (0 : Int))) 998244353)))
  ** ((( &( "S2" ) )) # Int64 |-> ((Z.rem (S2 + (Znth v squares (0 : Int))) 998244353)))
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((v + d) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + d)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (Pre vals freq)) (PreH2 : (1 <= ((@Zlength Int) (vals)))) (PreH3 : (((@Zlength Int) (vals)) <= 100000)) (PreH4 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH7 : (maxv = (maximum_value (vals)))) (PreH8 : (1 <= maxv)) (PreH9 : (maxv <= 100000)) (PreH10 : (1 <= d)) (PreH11 : (d <= maxv)) (PreH12 : ((0 : Int) <= cur)) (PreH13 : (cur < 998244353)) (PreH14 : ((0 : Int) <= k)) (PreH15 : (k <= 100000000000000)) (PreH16 : ((0 : Int) <= S)) (PreH17 : (S < 998244353)) (PreH18 : ((0 : Int) <= S2)) (PreH19 : (S2 < 998244353)) (PreH20 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH21 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH23 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH24 : (PeelState vals freq d 1 cur)) (PreH25 : (AnsExactPrefix vals freq maxv anslist d)) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((2 * d) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * d)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (Pre vals freq)) (PreH2 : (1 <= ((@Zlength Int) (vals)))) (PreH3 : (((@Zlength Int) (vals)) <= 100000)) (PreH4 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH7 : (maxv = (maximum_value (vals)))) (PreH8 : (1 <= maxv)) (PreH9 : (maxv <= 100000)) (PreH10 : (1 <= d)) (PreH11 : (d <= maxv)) (PreH12 : ((0 : Int) <= cur)) (PreH13 : (cur < 998244353)) (PreH14 : ((0 : Int) <= k)) (PreH15 : (k <= 100000000000000)) (PreH16 : ((0 : Int) <= S)) (PreH17 : (S < 998244353)) (PreH18 : ((0 : Int) <= S2)) (PreH19 : (S2 < 998244353)) (PreH20 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH21 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH23 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH24 : (PeelState vals freq d 1 cur)) (PreH25 : (AnsExactPrefix vals freq maxv anslist d)) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> ((Z.rem ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) 998244353)))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((v + d) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + d)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353)) ”
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353)) ”
)

noncomputable def solver_safety_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((-9223372036854775808) <= ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cur - (Z.rem (Znth v anslist (0 : Int)) 998244353))) ”
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cur - (Z.rem (Znth v anslist (0 : Int)) 998244353))) ”
)

noncomputable def solver_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((-9223372036854775808) <= (cur - (Z.rem (Znth v anslist (0 : Int)) 998244353))) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (((Znth v anslist (0 : Int)) ≠ (-9223372036854775808)) ∨ (998244353 ≠ (-1))) ” &&
  “ (998244353 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "S" ) )) # Int64 |-> (S))
  ** ((( &( "S2" ) )) # Int64 |-> (S2))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (998244353 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244353) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) ((@replace_Znth Int) (d) (cur) (anslist)))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ ((d - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d - 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) ((@replace_Znth Int) (d) (cur) (anslist)))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d < 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "sqsum" ) )) # Ptr |-> (sqsum))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "maxv" ) )) # Int |-> (maxv))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) ,
forall (PreH1 : (Pre vals freq)) (PreH2 : (1 <= ((@Zlength Int) (vals)))) (PreH3 : (((@Zlength Int) (vals)) <= 100000)) (PreH4 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH7 : (maxv = (maximum_value (vals)))) (PreH8 : (aggregate_arrays vals freq cnts sums squares maxv)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full_shape ans (maxv + 1))
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int), EX anslist : (List Int),
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ ((0 : Int) <= maxv) ” &&
  “ (maxv <= maxv) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts_2 (0 : Int))) ∧ ((Znth w cnts_2 (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums_2 (0 : Int)))) ∧ ((Znth w sums_2 (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares_2 (0 : Int)))) ∧ ((Znth w squares_2 (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((maxv < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (AnsExactPrefix vals freq maxv anslist maxv) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full ans (maxv + 1) anslist)
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) ,
forall (PreH1 : (Pre vals freq)) (PreH2 : (1 <= ((@Zlength Int) (vals)))) (PreH3 : (((@Zlength Int) (vals)) <= 100000)) (PreH4 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH7 : (maxv = (maximum_value (vals)))) (PreH8 : (aggregate_arrays vals freq cnts sums squares maxv)) ,
  (int64Array.full_shape ans (maxv + 1))
|--
  EX anslist : (List Int),
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ ((0 : Int) <= maxv) ” &&
  “ (maxv <= maxv) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((maxv < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (AnsExactPrefix vals freq maxv anslist maxv) ”
  &&  (int64Array.full ans (maxv + 1) anslist)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d >= 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int), EX anslist_2 : (List Int), EX t : Int,
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (1 <= t) ” &&
  “ (d = (t * d)) ” &&
  “ (d <= d) ” &&
  “ (d <= (maxv + d)) ” &&
  “ (((t - 1) * d) <= maxv) ” &&
  “ ((t - 1) <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((t - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 998244353) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ” &&
  “ (((@Zlength Int) (anslist_2)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts_2 (0 : Int))) ∧ ((Znth w cnts_2 (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums_2 (0 : Int)))) ∧ ((Znth w sums_2 (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares_2 (0 : Int)))) ∧ ((Znth w squares_2 (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist_2 (0 : Int))) ∧ ((Znth w anslist_2 (0 : Int)) < 998244353))) ” &&
  “ (PoolAggregate cnts_2 sums_2 squares_2 d (t - 1) (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ (AnsExactPrefix vals freq maxv anslist_2 d) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full ans (maxv + 1) anslist_2)
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d >= 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  TT && emp 
|--
  EX t : Int,
  “ (1 <= d) ” &&
  “ (1 <= t) ” &&
  “ (d = (t * d)) ” &&
  “ (d <= d) ” &&
  “ (d <= ((maximum_value (vals)) + d)) ” &&
  “ (((t - 1) * d) <= (maximum_value (vals))) ” &&
  “ ((t - 1) <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((t - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 998244353) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 998244353) ” &&
  “ (PoolAggregate cnts sums squares d (t - 1) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int), EX anslist_2 : (List Int), EX t_2 : Int,
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (1 <= t_2) ” &&
  “ ((v + d) = (t_2 * d)) ” &&
  “ (d <= (v + d)) ” &&
  “ ((v + d) <= (maxv + d)) ” &&
  “ (((t_2 - 1) * d) <= maxv) ” &&
  “ ((t_2 - 1) <= 100000) ” &&
  “ ((0 : Int) <= (k + (Znth v cnts (0 : Int)))) ” &&
  “ ((k + (Znth v cnts (0 : Int))) <= ((t_2 - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (Z.rem (S + (Znth v sums (0 : Int))) 998244353)) ” &&
  “ ((Z.rem (S + (Znth v sums (0 : Int))) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem (S2 + (Znth v squares (0 : Int))) 998244353)) ” &&
  “ ((Z.rem (S2 + (Znth v squares (0 : Int))) 998244353) < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ” &&
  “ (((@Zlength Int) (anslist_2)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts_2 (0 : Int))) ∧ ((Znth w cnts_2 (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums_2 (0 : Int)))) ∧ ((Znth w sums_2 (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares_2 (0 : Int)))) ∧ ((Znth w squares_2 (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist_2 (0 : Int))) ∧ ((Znth w anslist_2 (0 : Int)) < 998244353))) ” &&
  “ (PoolAggregate cnts_2 sums_2 squares_2 d (t_2 - 1) (k + (Znth v cnts (0 : Int))) (Z.rem (S + (Znth v sums (0 : Int))) 998244353) (Z.rem (S2 + (Znth v squares (0 : Int))) 998244353)) ” &&
  “ (AnsExactPrefix vals freq maxv anslist_2 d) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full ans (maxv + 1) anslist_2)
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  TT && emp 
|--
  EX t_2 : Int,
  “ (1 <= t_2) ” &&
  “ (((t * d) + d) = (t_2 * d)) ” &&
  “ (d <= ((t * d) + d)) ” &&
  “ (((t * d) + d) <= ((maximum_value (vals)) + d)) ” &&
  “ (((t_2 - 1) * d) <= (maximum_value (vals))) ” &&
  “ ((t_2 - 1) <= 100000) ” &&
  “ ((0 : Int) <= (k + (Znth (t * d) cnts (0 : Int)))) ” &&
  “ ((k + (Znth (t * d) cnts (0 : Int))) <= ((t_2 - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (Z.rem (S + (Znth (t * d) sums (0 : Int))) 998244353)) ” &&
  “ ((Z.rem (S + (Znth (t * d) sums (0 : Int))) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= (Z.rem (S2 + (Znth (t * d) squares (0 : Int))) 998244353)) ” &&
  “ ((Z.rem (S2 + (Znth (t * d) squares (0 : Int))) 998244353) < 998244353) ” &&
  “ (PoolAggregate cnts sums squares d (t_2 - 1) (k + (Znth (t * d) cnts (0 : Int))) (Z.rem (S + (Znth (t * d) sums (0 : Int))) 998244353) (Z.rem (S2 + (Znth (t * d) squares (0 : Int))) 998244353)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pool_closed_form (k) (S) (S2)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (v > maxv)) (PreH5 : (Pre vals freq)) (PreH6 : (1 <= ((@Zlength Int) (vals)))) (PreH7 : (((@Zlength Int) (vals)) <= 100000)) (PreH8 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH11 : (maxv = (maximum_value (vals)))) (PreH12 : (1 <= maxv)) (PreH13 : (maxv <= 100000)) (PreH14 : (1 <= d)) (PreH15 : (d <= maxv)) (PreH16 : (1 <= t)) (PreH17 : (v = (t * d))) (PreH18 : (d <= v)) (PreH19 : (v <= (maxv + d))) (PreH20 : (((t - 1) * d) <= maxv)) (PreH21 : ((t - 1) <= 100000)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= ((t - 1) * 1000000000))) (PreH24 : ((0 : Int) <= S)) (PreH25 : (S < 998244353)) (PreH26 : ((0 : Int) <= S2)) (PreH27 : (S2 < 998244353)) (PreH28 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH29 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH30 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH31 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH32 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH33 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int), EX anslist_2 : (List Int),
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 998244353) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ” &&
  “ (((@Zlength Int) (anslist_2)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts_2 (0 : Int))) ∧ ((Znth w cnts_2 (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums_2 (0 : Int)))) ∧ ((Znth w sums_2 (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares_2 (0 : Int)))) ∧ ((Znth w squares_2 (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist_2 (0 : Int))) ∧ ((Znth w anslist_2 (0 : Int)) < 998244353))) ” &&
  “ (PeelState vals freq d 1 retval) ” &&
  “ (AnsExactPrefix vals freq maxv anslist_2 d) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full ans (maxv + 1) anslist_2)
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pool_closed_form (k) (S) (S2)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (v > maxv)) (PreH5 : (Pre vals freq)) (PreH6 : (1 <= ((@Zlength Int) (vals)))) (PreH7 : (((@Zlength Int) (vals)) <= 100000)) (PreH8 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH11 : (maxv = (maximum_value (vals)))) (PreH12 : (1 <= maxv)) (PreH13 : (maxv <= 100000)) (PreH14 : (1 <= d)) (PreH15 : (d <= maxv)) (PreH16 : (1 <= t)) (PreH17 : (v = (t * d))) (PreH18 : (d <= v)) (PreH19 : (v <= (maxv + d))) (PreH20 : (((t - 1) * d) <= maxv)) (PreH21 : ((t - 1) <= 100000)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= ((t - 1) * 1000000000))) (PreH24 : ((0 : Int) <= S)) (PreH25 : (S < 998244353)) (PreH26 : ((0 : Int) <= S2)) (PreH27 : (S2 < 998244353)) (PreH28 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH29 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH30 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH31 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH32 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH33 : (AnsExactPrefix vals freq maxv anslist d)) ,
  TT && emp 
|--
  “ (PeelState vals freq d 1 retval) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (pool_closed_form (k) (S) (S2)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244353)) (PreH4 : (v > maxv)) (PreH5 : (Pre vals freq)) (PreH6 : (1 <= ((@Zlength Int) (vals)))) (PreH7 : (((@Zlength Int) (vals)) <= 100000)) (PreH8 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH11 : (maxv = (maximum_value (vals)))) (PreH12 : (1 <= maxv)) (PreH13 : (maxv <= 100000)) (PreH14 : (1 <= d)) (PreH15 : (d <= maxv)) (PreH16 : (1 <= t)) (PreH17 : (v = (t * d))) (PreH18 : (d <= v)) (PreH19 : (v <= (maxv + d))) (PreH20 : (((t - 1) * d) <= maxv)) (PreH21 : ((t - 1) <= 100000)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= ((t - 1) * 1000000000))) (PreH24 : ((0 : Int) <= S)) (PreH25 : (S < 998244353)) (PreH26 : ((0 : Int) <= S2)) (PreH27 : (S2 < 998244353)) (PreH28 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH29 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH30 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH31 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH32 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH33 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (PeelState vals freq d 1 retval)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (Pre vals freq)) (PreH2 : (1 <= ((@Zlength Int) (vals)))) (PreH3 : (((@Zlength Int) (vals)) <= 100000)) (PreH4 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH7 : (maxv = (maximum_value (vals)))) (PreH8 : (1 <= maxv)) (PreH9 : (maxv <= 100000)) (PreH10 : (1 <= d)) (PreH11 : (d <= maxv)) (PreH12 : ((0 : Int) <= cur)) (PreH13 : (cur < 998244353)) (PreH14 : ((0 : Int) <= k)) (PreH15 : (k <= 100000000000000)) (PreH16 : ((0 : Int) <= S)) (PreH17 : (S < 998244353)) (PreH18 : ((0 : Int) <= S2)) (PreH19 : (S2 < 998244353)) (PreH20 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH21 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH22 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH23 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH24 : (PeelState vals freq d 1 cur)) (PreH25 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int), EX anslist_2 : (List Int), EX t : Int,
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (2 <= t) ” &&
  “ ((2 * d) = (t * d)) ” &&
  “ ((2 * d) <= (2 * d)) ” &&
  “ ((2 * d) <= (maxv + d)) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur < 998244353) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ” &&
  “ (((@Zlength Int) (anslist_2)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts_2 (0 : Int))) ∧ ((Znth w cnts_2 (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums_2 (0 : Int)))) ∧ ((Znth w sums_2 (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares_2 (0 : Int)))) ∧ ((Znth w squares_2 (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist_2 (0 : Int))) ∧ ((Znth w anslist_2 (0 : Int)) < 998244353))) ” &&
  “ (PeelState vals freq d (t - 1) cur) ” &&
  “ (AnsExactPrefix vals freq maxv anslist_2 d) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full ans (maxv + 1) anslist_2)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int), EX anslist_2 : (List Int), EX t_2 : Int,
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (2 <= t_2) ” &&
  “ ((v + d) = (t_2 * d)) ” &&
  “ ((2 * d) <= (v + d)) ” &&
  “ ((v + d) <= (maxv + d)) ” &&
  “ ((0 : Int) <= (Z.rem ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) 998244353)) ” &&
  “ ((Z.rem ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) 998244353) < 998244353) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ” &&
  “ (((@Zlength Int) (anslist_2)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts_2 (0 : Int))) ∧ ((Znth w cnts_2 (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums_2 (0 : Int)))) ∧ ((Znth w sums_2 (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares_2 (0 : Int)))) ∧ ((Znth w squares_2 (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist_2 (0 : Int))) ∧ ((Znth w anslist_2 (0 : Int)) < 998244353))) ” &&
  “ (PeelState vals freq d (t_2 - 1) (Z.rem ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) 998244353)) ” &&
  “ (AnsExactPrefix vals freq maxv anslist_2 d) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full ans (maxv + 1) anslist_2)
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  TT && emp 
|--
  EX t_2 : Int,
  “ (2 <= t_2) ” &&
  “ (((t * d) + d) = (t_2 * d)) ” &&
  “ ((2 * d) <= ((t * d) + d)) ” &&
  “ (((t * d) + d) <= ((maximum_value (vals)) + d)) ” &&
  “ ((0 : Int) <= (Z.rem ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) 998244353)) ” &&
  “ ((Z.rem ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) 998244353) < 998244353) ” &&
  “ (PeelState vals freq d (t_2 - 1) (Z.rem ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) 998244353)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) ((@replace_Znth Int) (d) (cur) (anslist)))
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int), EX anslist_2 : (List Int),
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ ((0 : Int) <= (d - 1)) ” &&
  “ ((d - 1) <= maxv) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ” &&
  “ (((@Zlength Int) (anslist_2)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts_2 (0 : Int))) ∧ ((Znth w cnts_2 (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums_2 (0 : Int)))) ∧ ((Znth w sums_2 (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares_2 (0 : Int)))) ∧ ((Znth w squares_2 (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), ((((d - 1) < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist_2 (0 : Int))) ∧ ((Znth w anslist_2 (0 : Int)) < 998244353))) ” &&
  “ (AnsExactPrefix vals freq maxv anslist_2 (d - 1)) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full ans (maxv + 1) anslist_2)
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  TT && emp 
|--
  “ (AnsExactPrefix vals freq maxv ((@replace_Znth Int) (d) (cur) (anslist)) (d - 1)) ” &&
  “ forall (w : Int), ((((d - 1) < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w ((@replace_Znth Int) (d) (cur) (anslist)) (0 : Int))) ∧ ((Znth w ((@replace_Znth Int) (d) (cur) (anslist)) (0 : Int)) < 998244353))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (d) (cur) (anslist)))) = (maxv + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (AnsExactPrefix vals freq maxv ((@replace_Znth Int) (d) (cur) (anslist)) (d - 1))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  forall (w : Int), ((((d - 1) < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w ((@replace_Znth Int) (d) (cur) (anslist)) (0 : Int))) ∧ ((Znth w ((@replace_Znth Int) (d) (cur) (anslist)) (0 : Int)) < 998244353)))

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (((@Zlength Int) (((@replace_Znth Int) (d) (cur) (anslist)))) = (maxv + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d < 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
|--
  EX cnts_2 : (List Int), EX sums_2 : (List Int), EX squares_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib.Spec  vals freq (Znth 1 anslist (0 : Int))) ” &&
  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv) ”
  &&  (int64Array.full cnt (maxv + 1) cnts_2)
  ** (int64Array.full sum (maxv + 1) sums_2)
  ** (int64Array.full sqsum (maxv + 1) squares_2)
  ** (int64Array.full_shape ans (maxv + 1))
) ∨
(
forall (vals : (List Int)) (freq : (List Int)) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d < 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib.Spec  vals freq (Znth 1 anslist (0 : Int))) ”
  &&  (int64Array.full_shape ans (maxv + 1))
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d < 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib.Spec  vals freq (Znth 1 anslist (0 : Int))) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d < 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full ans (maxv + 1) anslist)
|--
  (int64Array.full_shape ans (maxv + 1))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (v <= maxv) ” &&
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (1 <= t) ” &&
  “ (v = (t * d)) ” &&
  “ (d <= v) ” &&
  “ (v <= (maxv + d)) ” &&
  “ (((t - 1) * d) <= maxv) ” &&
  “ ((t - 1) <= 100000) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= ((t - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (PoolAggregate cnts sums squares d (t - 1) k S S2) ” &&
  “ (AnsExactPrefix vals freq maxv anslist d) ”
  &&  (((cnt + (v * sizeof(INT64)))) # Int64 |-> ((Znth v cnts (0 : Int))))
  ** (int64Array.missing_i cnt v (0 : Int) (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (v <= maxv) ” &&
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (1 <= t) ” &&
  “ (v = (t * d)) ” &&
  “ (d <= v) ” &&
  “ (v <= (maxv + d)) ” &&
  “ (((t - 1) * d) <= maxv) ” &&
  “ ((t - 1) <= 100000) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= ((t - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (PoolAggregate cnts sums squares d (t - 1) k S S2) ” &&
  “ (AnsExactPrefix vals freq maxv anslist d) ”
  &&  (((sum + (v * sizeof(INT64)))) # Int64 |-> ((Znth v sums (0 : Int))))
  ** (int64Array.missing_i sum v (0 : Int) (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (v <= maxv) ” &&
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (1 <= t) ” &&
  “ (v = (t * d)) ” &&
  “ (d <= v) ” &&
  “ (v <= (maxv + d)) ” &&
  “ (((t - 1) * d) <= maxv) ” &&
  “ ((t - 1) <= 100000) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= ((t - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (PoolAggregate cnts sums squares d (t - 1) k S S2) ” &&
  “ (AnsExactPrefix vals freq maxv anslist d) ”
  &&  (((sqsum + (v * sizeof(INT64)))) # Int64 |-> ((Znth v squares (0 : Int))))
  ** (int64Array.missing_i sqsum v (0 : Int) (maxv + 1) squares)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full ans (maxv + 1) anslist)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (1 <= t)) (PreH14 : (v = (t * d))) (PreH15 : (d <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : (((t - 1) * d) <= maxv)) (PreH18 : ((t - 1) <= 100000)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= ((t - 1) * 1000000000))) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PoolAggregate cnts sums squares d (t - 1) k S S2)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (v > maxv) ” &&
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (1 <= t) ” &&
  “ (v = (t * d)) ” &&
  “ (d <= v) ” &&
  “ (v <= (maxv + d)) ” &&
  “ (((t - 1) * d) <= maxv) ” &&
  “ ((t - 1) <= 100000) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= ((t - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (PoolAggregate cnts sums squares d (t - 1) k S S2) ” &&
  “ (AnsExactPrefix vals freq maxv anslist d) ”
  &&  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v <= maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (v <= maxv) ” &&
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (2 <= t) ” &&
  “ (v = (t * d)) ” &&
  “ ((2 * d) <= v) ” &&
  “ (v <= (maxv + d)) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur < 998244353) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (PeelState vals freq d (t - 1) cur) ” &&
  “ (AnsExactPrefix vals freq maxv anslist d) ”
  &&  (((ans + (v * sizeof(INT64)))) # Int64 |-> ((Znth v anslist (0 : Int))))
  ** (int64Array.missing_i ans v (0 : Int) (maxv + 1) anslist)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (t : Int) (d : Int) (v : Int) (cur : Int) (k : Int) (S : Int) (S2 : Int) ,
forall (PreH1 : (v > maxv)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : (1 <= d)) (PreH12 : (d <= maxv)) (PreH13 : (2 <= t)) (PreH14 : (v = (t * d))) (PreH15 : ((2 * d) <= v)) (PreH16 : (v <= (maxv + d))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur < 998244353)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000000000000)) (PreH21 : ((0 : Int) <= S)) (PreH22 : (S < 998244353)) (PreH23 : ((0 : Int) <= S2)) (PreH24 : (S2 < 998244353)) (PreH25 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH26 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH27 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH28 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH29 : (PeelState vals freq d (t - 1) cur)) (PreH30 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (v > maxv) ” &&
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= maxv) ” &&
  “ (2 <= t) ” &&
  “ (v = (t * d)) ” &&
  “ ((2 * d) <= v) ” &&
  “ (v <= (maxv + d)) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur < 998244353) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000000000000) ” &&
  “ ((0 : Int) <= S) ” &&
  “ (S < 998244353) ” &&
  “ ((0 : Int) <= S2) ” &&
  “ (S2 < 998244353) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (PeelState vals freq d (t - 1) cur) ” &&
  “ (AnsExactPrefix vals freq maxv anslist d) ”
  &&  (((ans + (d * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i ans d (0 : Int) (maxv + 1) anslist)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vals : (List Int)) (freq : (List Int)) (cnt : Int) (sum : Int) (sqsum : Int) (ans : Int) (maxv : Int) (cnts : (List Int)) (sums : (List Int)) (squares : (List Int)) (anslist : (List Int)) (d : Int) ,
forall (PreH1 : (d < 1)) (PreH2 : (Pre vals freq)) (PreH3 : (1 <= ((@Zlength Int) (vals)))) (PreH4 : (((@Zlength Int) (vals)) <= 100000)) (PreH5 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000)))) (PreH8 : (maxv = (maximum_value (vals)))) (PreH9 : (1 <= maxv)) (PreH10 : (maxv <= 100000)) (PreH11 : ((0 : Int) <= d)) (PreH12 : (d <= maxv)) (PreH13 : (aggregate_arrays vals freq cnts sums squares maxv)) (PreH14 : (((@Zlength Int) (anslist)) = (maxv + 1))) (PreH15 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353)))) (PreH16 : forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353)))) (PreH17 : (AnsExactPrefix vals freq maxv anslist d)) ,
  (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)
  ** (int64Array.full ans (maxv + 1) anslist)
|--
  “ (d < 1) ” &&
  “ (Pre vals freq) ” &&
  “ (1 <= ((@Zlength Int) (vals))) ” &&
  “ (((@Zlength Int) (vals)) <= 100000) ” &&
  “ (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) ” &&
  “ (maxv = (maximum_value (vals))) ” &&
  “ (1 <= maxv) ” &&
  “ (maxv <= 100000) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d <= maxv) ” &&
  “ (aggregate_arrays vals freq cnts sums squares maxv) ” &&
  “ (((@Zlength Int) (anslist)) = (maxv + 1)) ” &&
  “ forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int)) < 998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int)) < 998244353))) ” &&
  “ forall (w : Int), (((d < w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w anslist (0 : Int))) ∧ ((Znth w anslist (0 : Int)) < 998244353))) ” &&
  “ (AnsExactPrefix vals freq maxv anslist d) ”
  &&  (((ans + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 anslist (0 : Int))))
  ** (int64Array.missing_i ans 1 (0 : Int) (maxv + 1) anslist)
  ** (int64Array.full cnt (maxv + 1) cnts)
  ** (int64Array.full sum (maxv + 1) sums)
  ** (int64Array.full sqsum (maxv + 1) squares)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_powmod_safety_wit_1 : powmod_safety_wit_1 (programVariables := programVariables)
  proof_of_powmod_safety_wit_2 : powmod_safety_wit_2 (programVariables := programVariables)
  proof_of_powmod_safety_wit_3 : powmod_safety_wit_3 (programVariables := programVariables)
  proof_of_powmod_safety_wit_4 : powmod_safety_wit_4 (programVariables := programVariables)
  proof_of_powmod_safety_wit_5 : powmod_safety_wit_5 (programVariables := programVariables)
  proof_of_powmod_safety_wit_6 : powmod_safety_wit_6 (programVariables := programVariables)
  proof_of_powmod_safety_wit_7 : powmod_safety_wit_7 (programVariables := programVariables)
  proof_of_powmod_safety_wit_8 : powmod_safety_wit_8 (programVariables := programVariables)
  proof_of_powmod_safety_wit_9 : powmod_safety_wit_9 (programVariables := programVariables)
  proof_of_powmod_safety_wit_10 : powmod_safety_wit_10 (programVariables := programVariables)
  proof_of_powmod_safety_wit_11 : powmod_safety_wit_11 (programVariables := programVariables)
  proof_of_powmod_safety_wit_12 : powmod_safety_wit_12 (programVariables := programVariables)
  proof_of_powmod_safety_wit_13 : powmod_safety_wit_13 (programVariables := programVariables)
  proof_of_powmod_safety_wit_14 : powmod_safety_wit_14 (programVariables := programVariables)
  proof_of_powmod_safety_wit_15 : powmod_safety_wit_15 (programVariables := programVariables)
  proof_of_powmod_safety_wit_16 : powmod_safety_wit_16 (programVariables := programVariables)
  proof_of_powmod_safety_wit_17 : powmod_safety_wit_17 (programVariables := programVariables)
  proof_of_powmod_safety_wit_18 : powmod_safety_wit_18 (programVariables := programVariables)
  proof_of_powmod_safety_wit_19 : powmod_safety_wit_19 (programVariables := programVariables)
  proof_of_powmod_safety_wit_20 : powmod_safety_wit_20 (programVariables := programVariables)
  proof_of_powmod_safety_wit_21 : powmod_safety_wit_21 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_1 : pool_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_2 : pool_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_3 : pool_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_5 : pool_sum_safety_wit_5 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_6 : pool_sum_safety_wit_6 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_7 : pool_sum_safety_wit_7 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_8 : pool_sum_safety_wit_8 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_9 : pool_sum_safety_wit_9 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_10 : pool_sum_safety_wit_10 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_11 : pool_sum_safety_wit_11 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_12 : pool_sum_safety_wit_12 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_13 : pool_sum_safety_wit_13 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_14 : pool_sum_safety_wit_14 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_16 : pool_sum_safety_wit_16 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_17 : pool_sum_safety_wit_17 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_18 : pool_sum_safety_wit_18 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_20 : pool_sum_safety_wit_20 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_21 : pool_sum_safety_wit_21 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_22 : pool_sum_safety_wit_22 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_23 : pool_sum_safety_wit_23 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_24 : pool_sum_safety_wit_24 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_25 : pool_sum_safety_wit_25 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_26 : pool_sum_safety_wit_26 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_27 : pool_sum_safety_wit_27 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_30 : pool_sum_safety_wit_30 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_31 : pool_sum_safety_wit_31 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_32 : pool_sum_safety_wit_32 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_33 : pool_sum_safety_wit_33 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_34 : pool_sum_safety_wit_34 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_35 : pool_sum_safety_wit_35 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_36 : pool_sum_safety_wit_36 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_37 : pool_sum_safety_wit_37 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_38 : pool_sum_safety_wit_38 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_41 : pool_sum_safety_wit_41 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_42 : pool_sum_safety_wit_42 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_45 : pool_sum_safety_wit_45 (programVariables := programVariables)
  proof_of_pool_sum_partial_solve_wit_1 : pool_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pool_sum_partial_solve_wit_2 : pool_sum_partial_solve_wit_2 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_powmod_entail_wit_1_1 : powmod_entail_wit_1_1 (programVariables := programVariables)
  proof_of_powmod_entail_wit_1_2 : powmod_entail_wit_1_2 (programVariables := programVariables)
  proof_of_powmod_entail_wit_2_1 : powmod_entail_wit_2_1 (programVariables := programVariables)
  proof_of_powmod_entail_wit_2_2 : powmod_entail_wit_2_2 (programVariables := programVariables)
  proof_of_powmod_return_wit_1 : powmod_return_wit_1 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_4 : pool_sum_safety_wit_4 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_15 : pool_sum_safety_wit_15 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_19 : pool_sum_safety_wit_19 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_28 : pool_sum_safety_wit_28 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_29 : pool_sum_safety_wit_29 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_39 : pool_sum_safety_wit_39 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_40 : pool_sum_safety_wit_40 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_43 : pool_sum_safety_wit_43 (programVariables := programVariables)
  proof_of_pool_sum_safety_wit_44 : pool_sum_safety_wit_44 (programVariables := programVariables)
  proof_of_pool_sum_return_wit_1 : pool_sum_return_wit_1 (programVariables := programVariables)
  proof_of_pool_sum_return_wit_2 : pool_sum_return_wit_2 (programVariables := programVariables)
  proof_of_pool_sum_return_wit_3 : pool_sum_return_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal
