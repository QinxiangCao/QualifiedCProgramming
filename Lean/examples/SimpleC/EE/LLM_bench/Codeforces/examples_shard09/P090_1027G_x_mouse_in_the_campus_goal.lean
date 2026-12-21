import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P090_1027G_x_mouse_in_the_campus_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def mulmod_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  ((( &( "r" ) )) # UInt64 |->_)
  ** ((( &( "a" ) )) # UInt64 |-> (a))
  ** ((( &( "b" ) )) # UInt64 |-> (b))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mulmod_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  ((( &( "r" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # UInt64 |-> (a))
  ** ((( &( "b" ) )) # UInt64 |-> (b))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
|--
  “ (modulus ≠ (0 : Int)) ”

noncomputable def mulmod_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  ((( &( "r" ) )) # UInt64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # UInt64 |-> ((Z.rem a modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
|--
  “ (modulus ≠ (0 : Int)) ”

noncomputable def mulmod_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= a)) (PreH7 : ((0 : Int) <= b)) (PreH8 : ((0 : Int) <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r)) (PreH15 : (b_2 ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((r + a_2) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (((r + a_2) - modulus)))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((r + a_2) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (((r + a_2) - modulus)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((r + a_2) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> ((r + a_2)))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((r + a_2) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> ((r + a_2)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= a)) (PreH7 : ((0 : Int) <= b)) (PreH8 : ((0 : Int) <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r)) (PreH15 : (b_2 ≠ (0 : Int))) (PreH16 : ((Z.land b_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= a)) (PreH7 : ((0 : Int) <= b)) (PreH8 : ((0 : Int) <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r)) (PreH15 : (b_2 ≠ (0 : Int))) (PreH16 : ((Z.land b_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (((r + a_2) - modulus)))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (((r + a_2) - modulus)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> ((r + a_2)))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> ((r + a_2)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64))))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (((r + a_2) - modulus)))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64))))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (((r + a_2) - modulus)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64))))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> ((r + a_2)))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64))))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> ((r + a_2)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64))))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def mulmod_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "a" ) )) # UInt64 |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64))))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mulmod_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= (Z.rem a modulus)) ” &&
  “ ((Z.rem a modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.rem b modulus)) ” &&
  “ ((Z.rem b modulus) < modulus) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ (MulLoopState a b modulus (Z.rem a modulus) (Z.rem b modulus) (0 : Int)) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (Z.rem a0 modulus0) (Z.rem b0 modulus0) (0 : Int)) ” &&
  “ ((Z.rem b0 modulus0) < modulus0) ” &&
  “ ((0 : Int) <= (Z.rem b0 modulus0)) ” &&
  “ ((Z.rem a0 modulus0) < modulus0) ” &&
  “ ((0 : Int) <= (Z.rem a0 modulus0)) ”
  &&  emp
)

noncomputable def mulmod_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  (MulLoopState a0 b0 modulus0 (Z.rem a0 modulus0) (Z.rem b0 modulus0) (0 : Int))

noncomputable def mulmod_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  ((Z.rem b0 modulus0) < modulus0)

noncomputable def mulmod_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  ((0 : Int) <= (Z.rem b0 modulus0))

noncomputable def mulmod_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  ((Z.rem a0 modulus0) < modulus0)

noncomputable def mulmod_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= a0)) (PreH7 : (a0 <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b0)) (PreH9 : (b0 <= 18446744073709551615)) ,
  ((0 : Int) <= (Z.rem a0 modulus0))

noncomputable def mulmod_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)) ” &&
  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((Z.shiftr b_2 1) < modulus) ” &&
  “ ((0 : Int) <= ((r + a_2) - modulus)) ” &&
  “ (((r + a_2) - modulus) < modulus) ” &&
  “ (MulLoopState a b modulus ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus) (Z.shiftr b_2 1) ((r + a_2) - modulus)) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) (Z.shiftr b_2 1) ((r + a_2) - modulus0)) ” &&
  “ ((Z.shiftr b_2 1) < modulus0) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) < modulus0) ”
  &&  emp
)

noncomputable def mulmod_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) (Z.shiftr b_2 1) ((r + a_2) - modulus0))

noncomputable def mulmod_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr b_2 1) < modulus0)

noncomputable def mulmod_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr b_2 1))

noncomputable def mulmod_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) < modulus0)

noncomputable def mulmod_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)) ” &&
  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((Z.shiftr b_2 1) < modulus) ” &&
  “ ((0 : Int) <= (r + a_2)) ” &&
  “ ((r + a_2) < modulus) ” &&
  “ (MulLoopState a b modulus ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus) (Z.shiftr b_2 1) (r + a_2)) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) (Z.shiftr b_2 1) (r + a_2)) ” &&
  “ ((Z.shiftr b_2 1) < modulus0) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) < modulus0) ”
  &&  emp
)

noncomputable def mulmod_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) (Z.shiftr b_2 1) (r + a_2))

noncomputable def mulmod_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr b_2 1) < modulus0)

noncomputable def mulmod_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr b_2 1))

noncomputable def mulmod_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) < modulus0)

noncomputable def mulmod_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus)) ” &&
  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((Z.shiftr b_2 1) < modulus) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus) ” &&
  “ (MulLoopState a b modulus ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus) (Z.shiftr b_2 1) r) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) (Z.shiftr b_2 1) r) ” &&
  “ ((Z.shiftr b_2 1) < modulus0) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) < modulus0) ”
  &&  emp
)

noncomputable def mulmod_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) (Z.shiftr b_2 1) r)

noncomputable def mulmod_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((Z.shiftr b_2 1) < modulus0)

noncomputable def mulmod_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr b_2 1))

noncomputable def mulmod_entail_wit_2_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0) < modulus0)

noncomputable def mulmod_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ” &&
  “ ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((Z.shiftr b_2 1) < modulus) ” &&
  “ ((0 : Int) <= ((r + a_2) - modulus)) ” &&
  “ (((r + a_2) - modulus) < modulus) ” &&
  “ (MulLoopState a b modulus (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) ((r + a_2) - modulus)) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) ((r + a_2) - modulus0)) ” &&
  “ ((Z.shiftr b_2 1) < modulus0) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  emp
)

noncomputable def mulmod_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) ((r + a_2) - modulus0))

noncomputable def mulmod_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr b_2 1) < modulus0)

noncomputable def mulmod_entail_wit_2_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr b_2 1))

noncomputable def mulmod_entail_wit_2_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))

noncomputable def mulmod_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ” &&
  “ ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((Z.shiftr b_2 1) < modulus) ” &&
  “ ((0 : Int) <= (r + a_2)) ” &&
  “ ((r + a_2) < modulus) ” &&
  “ (MulLoopState a b modulus (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) (r + a_2)) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) (r + a_2)) ” &&
  “ ((Z.shiftr b_2 1) < modulus0) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  emp
)

noncomputable def mulmod_entail_wit_2_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) (r + a_2))

noncomputable def mulmod_entail_wit_2_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr b_2 1) < modulus0)

noncomputable def mulmod_entail_wit_2_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr b_2 1))

noncomputable def mulmod_entail_wit_2_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : ((0 : Int) <= a)) (PreH9 : ((0 : Int) <= b)) (PreH10 : ((0 : Int) <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : ((0 : Int) <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r)) (PreH17 : (b_2 ≠ (0 : Int))) (PreH18 : ((Z.land b_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))

noncomputable def mulmod_entail_wit_2_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= a) ” &&
  “ ((0 : Int) <= b) ” &&
  “ ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ” &&
  “ ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((Z.shiftr b_2 1) < modulus) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus) ” &&
  “ (MulLoopState a b modulus (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) r) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) r) ” &&
  “ ((Z.shiftr b_2 1) < modulus0) ” &&
  “ ((0 : Int) <= (Z.shiftr b_2 1)) ” &&
  “ ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  emp
)

noncomputable def mulmod_entail_wit_2_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) r)

noncomputable def mulmod_entail_wit_2_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((Z.shiftr b_2 1) < modulus0)

noncomputable def mulmod_entail_wit_2_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr b_2 1))

noncomputable def mulmod_entail_wit_2_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : ((0 : Int) <= a)) (PreH8 : ((0 : Int) <= b)) (PreH9 : ((0 : Int) <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : ((0 : Int) <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r)) (PreH16 : (b_2 ≠ (0 : Int))) (PreH17 : ((Z.land b_2 1) = (0 : Int))) ,
  ((0 : Int) <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))

noncomputable def mulmod_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= a)) (PreH7 : ((0 : Int) <= b)) (PreH8 : ((0 : Int) <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r)) (PreH15 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (r = (Z.rem (a0 * b0) modulus0)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus0) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= a)) (PreH7 : ((0 : Int) <= b)) (PreH8 : ((0 : Int) <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r)) (PreH15 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (r = (Z.rem (a0 * b0) modulus0)) ”
  &&  emp
)

noncomputable def mulmod_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (modulus0 : Int) (a : Int) (b : Int) (modulus : Int) (a_2 : Int) (b_2 : Int) (r : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= a)) (PreH7 : ((0 : Int) <= b)) (PreH8 : ((0 : Int) <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r)) (PreH15 : (b_2 = (0 : Int))) ,
  (r = (Z.rem (a0 * b0) modulus0))

noncomputable def powmod_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  ((( &( "r" ) )) # UInt64 |->_)
  ** ((( &( "b" ) )) # UInt64 |-> (b))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
|--
  “ (modulus ≠ (0 : Int)) ”

noncomputable def powmod_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  ((( &( "r" ) )) # UInt64 |->_)
  ** ((( &( "b" ) )) # UInt64 |-> (b))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  ((( &( "r" ) )) # UInt64 |-> ((Z.rem 1 modulus)))
  ** ((( &( "b" ) )) # UInt64 |-> (b))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
|--
  “ (modulus ≠ (0 : Int)) ”

noncomputable def powmod_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH14 : (e_2 ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
  ** ((( &( "e" ) )) # UInt64 |-> (e_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = (Z.rem (r * b_2) modulus))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : ((0 : Int) <= base)) (PreH13 : ((0 : Int) <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : ((0 : Int) <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : ((0 : Int) <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH20 : (e_2 ≠ (0 : Int))) (PreH21 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "b" ) )) # UInt64 |-> (retval_2))
  ** ((( &( "e" ) )) # UInt64 |-> (e_2))
  ** ((( &( "r" ) )) # UInt64 |-> (retval))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def powmod_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = (Z.rem (r * b_2) modulus))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : ((0 : Int) <= base)) (PreH13 : ((0 : Int) <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : ((0 : Int) <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : ((0 : Int) <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH20 : (e_2 ≠ (0 : Int))) (PreH21 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "b" ) )) # UInt64 |-> (retval_2))
  ** ((( &( "e" ) )) # UInt64 |-> (e_2))
  ** ((( &( "r" ) )) # UInt64 |-> (retval))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "b" ) )) # UInt64 |-> (retval))
  ** ((( &( "e" ) )) # UInt64 |-> (e_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def powmod_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "b" ) )) # UInt64 |-> (retval))
  ** ((( &( "e" ) )) # UInt64 |-> (e_2))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def powmod_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  TT && emp 
|--
  “ (base = b) ” &&
  “ (exponent = e) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= base) ” &&
  “ ((0 : Int) <= (Z.rem b modulus)) ” &&
  “ ((Z.rem b modulus) < modulus) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= exponent) ” &&
  “ ((0 : Int) <= (Z.rem 1 modulus)) ” &&
  “ ((Z.rem 1 modulus) < modulus) ” &&
  “ (PowLoopState base exponent modulus (Z.rem b modulus) e (Z.rem 1 modulus)) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  TT && emp 
|--
  “ (PowLoopState base exponent modulus0 (Z.rem base modulus0) exponent (Z.rem 1 modulus0)) ” &&
  “ ((Z.rem 1 modulus0) < modulus0) ” &&
  “ ((0 : Int) <= (Z.rem 1 modulus0)) ” &&
  “ ((Z.rem base modulus0) < modulus0) ” &&
  “ ((0 : Int) <= (Z.rem base modulus0)) ”
  &&  emp
)

noncomputable def powmod_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  (PowLoopState base exponent modulus0 (Z.rem base modulus0) exponent (Z.rem 1 modulus0))

noncomputable def powmod_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  ((Z.rem 1 modulus0) < modulus0)

noncomputable def powmod_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  ((0 : Int) <= (Z.rem 1 modulus0))

noncomputable def powmod_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  ((Z.rem base modulus0) < modulus0)

noncomputable def powmod_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) ,
forall (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= 18446744073709551615)) (PreH8 : ((0 : Int) <= exponent)) (PreH9 : (exponent <= 100000000000000)) ,
  ((0 : Int) <= (Z.rem base modulus0))

noncomputable def powmod_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = (Z.rem (r * b_2) modulus))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : ((0 : Int) <= base)) (PreH13 : ((0 : Int) <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : ((0 : Int) <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : ((0 : Int) <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH20 : (e_2 ≠ (0 : Int))) (PreH21 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (base = b) ” &&
  “ (exponent = e) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= base) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= exponent) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < modulus) ” &&
  “ (PowLoopState base exponent modulus retval_2 (Z.shiftr e_2 1) retval) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = (Z.rem (r * b_2) modulus))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : ((0 : Int) <= base)) (PreH13 : ((0 : Int) <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : ((0 : Int) <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : ((0 : Int) <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH20 : (e_2 ≠ (0 : Int))) (PreH21 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PowLoopState base exponent modulus0 (Z.rem (b_2 * b_2) modulus0) (Z.shiftr e_2 1) (Z.rem (r * b_2) modulus0)) ” &&
  “ ((Z.shiftr e_2 1) <= exponent) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ”
  &&  emp
)

noncomputable def powmod_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = (Z.rem (r * b_2) modulus))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : ((0 : Int) <= base)) (PreH13 : ((0 : Int) <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : ((0 : Int) <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : ((0 : Int) <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH20 : (e_2 ≠ (0 : Int))) (PreH21 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  (PowLoopState base exponent modulus0 (Z.rem (b_2 * b_2) modulus0) (Z.shiftr e_2 1) (Z.rem (r * b_2) modulus0))

noncomputable def powmod_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = (Z.rem (r * b_2) modulus))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : ((0 : Int) <= base)) (PreH13 : ((0 : Int) <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : ((0 : Int) <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : ((0 : Int) <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH20 : (e_2 ≠ (0 : Int))) (PreH21 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr e_2 1) <= exponent)

noncomputable def powmod_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = (Z.rem (r * b_2) modulus))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : ((0 : Int) <= base)) (PreH13 : ((0 : Int) <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : ((0 : Int) <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : ((0 : Int) <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH20 : (e_2 ≠ (0 : Int))) (PreH21 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def powmod_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (base = b) ” &&
  “ (exponent = e) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= base) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < modulus) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= exponent) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus) ” &&
  “ (PowLoopState base exponent modulus retval (Z.shiftr e_2 1) r) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (PowLoopState base exponent modulus0 (Z.rem (b_2 * b_2) modulus0) (Z.shiftr e_2 1) r) ” &&
  “ ((Z.shiftr e_2 1) <= exponent) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ”
  &&  emp
)

noncomputable def powmod_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) = (0 : Int))) ,
  (PowLoopState base exponent modulus0 (Z.rem (b_2 * b_2) modulus0) (Z.shiftr e_2 1) r)

noncomputable def powmod_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.shiftr e_2 1) <= exponent)

noncomputable def powmod_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (b_2 * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def powmod_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH14 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (r = (Z.rem (Z.pow (base) (exponent)) modulus0)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus0) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH14 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (r = (Z.rem (Z.pow (base) (exponent)) modulus0)) ”
  &&  emp
)

noncomputable def powmod_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH14 : (e_2 = (0 : Int))) ,
  (r = (Z.rem (Z.pow (base) (exponent)) modulus0))

noncomputable def powmod_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH14 : (e_2 ≠ (0 : Int))) (PreH15 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (r = r) ” &&
  “ (b_2 = b_2) ” &&
  “ (modulus = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= 18446744073709551615) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 18446744073709551615) ” &&
  “ (base = b) ” &&
  “ (exponent = e) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= base) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 < modulus) ” &&
  “ ((0 : Int) <= e_2) ” &&
  “ (e_2 <= exponent) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus) ” &&
  “ (PowLoopState base exponent modulus b_2 e_2 r) ” &&
  “ (e_2 ≠ (0 : Int)) ” &&
  “ ((Z.land e_2 1) ≠ (0 : Int)) ”
  &&  emp

noncomputable def powmod_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (r * b_2) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : ((0 : Int) <= base)) (PreH10 : ((0 : Int) <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : ((0 : Int) <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH17 : (e_2 ≠ (0 : Int))) (PreH18 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (b_2 = b_2) ” &&
  “ (b_2 = b_2) ” &&
  “ (modulus = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 18446744073709551615) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 18446744073709551615) ” &&
  “ (retval = (Z.rem (r * b_2) modulus)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < modulus) ” &&
  “ (base = b) ” &&
  “ (exponent = e) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= base) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 < modulus) ” &&
  “ ((0 : Int) <= e_2) ” &&
  “ (e_2 <= exponent) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus) ” &&
  “ (PowLoopState base exponent modulus b_2 e_2 r) ” &&
  “ (e_2 ≠ (0 : Int)) ” &&
  “ ((Z.land e_2 1) ≠ (0 : Int)) ”
  &&  emp

noncomputable def powmod_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (exponent : Int) (modulus0 : Int) (b : Int) (e : Int) (modulus : Int) (b_2 : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : ((0 : Int) <= base)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r)) (PreH14 : (e_2 ≠ (0 : Int))) (PreH15 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (b_2 = b_2) ” &&
  “ (b_2 = b_2) ” &&
  “ (modulus = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 18446744073709551615) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 18446744073709551615) ” &&
  “ (base = b) ” &&
  “ (exponent = e) ” &&
  “ (modulus0 = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= base) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 < modulus) ” &&
  “ ((0 : Int) <= e_2) ” &&
  “ (e_2 <= exponent) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < modulus) ” &&
  “ (PowLoopState base exponent modulus b_2 e_2 r) ” &&
  “ (e_2 ≠ (0 : Int)) ” &&
  “ ((Z.land e_2 1) = (0 : Int)) ”
  &&  emp

noncomputable def gcd__safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 ≠ (0 : Int))) ,
  ((( &( "t" ) )) # UInt64 |->_)
  ** ((( &( "a" ) )) # UInt64 |-> (a_2))
  ** ((( &( "b" ) )) # UInt64 |-> (b_2))
|--
  “ (b_2 ≠ (0 : Int)) ”

noncomputable def gcd__entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : (a0 <= 100000000000000)) (PreH5 : ((0 : Int) <= b0)) (PreH6 : (b0 <= 100000000000000)) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ ((0 : Int) <= a0) ” &&
  “ ((0 : Int) <= b0) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 100000000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 100000000000000) ” &&
  “ (GcdLoopState a0 b0 a b) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : (a0 <= 100000000000000)) (PreH5 : ((0 : Int) <= b0)) (PreH6 : (b0 <= 100000000000000)) ,
  TT && emp 
|--
  “ (GcdLoopState a0 b0 a0 b0) ”
  &&  emp
)

noncomputable def gcd__entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : (a0 <= 100000000000000)) (PreH5 : ((0 : Int) <= b0)) (PreH6 : (b0 <= 100000000000000)) ,
  (GcdLoopState a0 b0 a0 b0)

noncomputable def gcd__entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (a0 = a) ” &&
  “ (b0 = b) ” &&
  “ ((0 : Int) <= a0) ” &&
  “ ((0 : Int) <= b0) ” &&
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 100000000000000) ” &&
  “ (GcdLoopState a0 b0 b_2 (Z.rem a_2 b_2)) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (GcdLoopState a0 b0 b_2 (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ”
  &&  emp
)

noncomputable def gcd__entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 ≠ (0 : Int))) ,
  (GcdLoopState a0 b0 b_2 (Z.rem a_2 b_2))

noncomputable def gcd__entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 ≠ (0 : Int))) ,
  ((Z.rem a_2 b_2) <= 100000000000000)

noncomputable def gcd__entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem a_2 b_2))

noncomputable def gcd__return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (Zgcd (a0) (b0))) ” &&
  “ ((0 : Int) <= a_2) ” &&
  “ (a_2 <= (a0 + b0)) ”
  &&  emp
) ∨
(
forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 <= (a0 + b0)) ” &&
  “ (a_2 = (Zgcd (a0) (b0))) ”
  &&  emp
)

noncomputable def gcd__return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 = (0 : Int))) ,
  (a_2 <= (a0 + b0))

noncomputable def gcd__return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a0 : Int) (b0 : Int) (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : ((0 : Int) <= a0)) (PreH4 : ((0 : Int) <= b0)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : ((0 : Int) <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2)) (PreH10 : (b_2 = (0 : Int))) ,
  (a_2 = (Zgcd (a0) (b0)))

noncomputable def order_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (x = x0)) (PreH2 : (modulus = modulus0)) (PreH3 : (phi = phi0)) (PreH4 : (modulus0 <= 100000000000000)) (PreH5 : (OrderInput x0 modulus0 phi0)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus ≠ 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  ((( &( "q" ) )) # UInt64 |->_)
  ** ((( &( "t" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (phi))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def order_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((q * q) <= t)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000001)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderTrialStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (q ≠ (0 : Int)) ”

noncomputable def order_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((q * q) <= t)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000001)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderTrialStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def order_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : ((0 : Int) < t)) (PreH9 : (t <= phi)) (PreH10 : ((0 : Int) < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderFactorStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (q ≠ (0 : Int)) ”

noncomputable def order_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : ((0 : Int) < t)) (PreH9 : (t <= phi)) (PreH10 : ((0 : Int) < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderFactorStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def order_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (q ≠ (0 : Int)) ”

noncomputable def order_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : ((0 : Int) < t)) (PreH9 : (t <= phi)) (PreH10 : ((0 : Int) < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (q ≠ (0 : Int)) ”

noncomputable def order_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : ((0 : Int) < t)) (PreH9 : (t <= phi)) (PreH10 : ((0 : Int) < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def order_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (q ≠ (0 : Int)) ”

noncomputable def order_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : ((Z.rem ord q) = (0 : Int))) (PreH5 : (x0 = x)) (PreH6 : (modulus0 = modulus)) (PreH7 : (phi0 = phi)) (PreH8 : (1 < modulus)) (PreH9 : (modulus <= 100000000000000)) (PreH10 : (2 <= q)) (PreH11 : (q <= 10000000)) (PreH12 : ((0 : Int) < t)) (PreH13 : (t <= phi)) (PreH14 : ((0 : Int) < ord)) (PreH15 : (ord <= phi)) (PreH16 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (q ≠ (0 : Int)) ”

noncomputable def order_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord q) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((q * q) > t)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000001)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderTrialStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (1 < t)) (PreH7 : (t <= phi)) (PreH8 : ((0 : Int) < ord)) (PreH9 : (ord <= phi)) (PreH10 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (t ≠ (0 : Int)) ”

noncomputable def order_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (1 < t)) (PreH7 : (t <= phi)) (PreH8 : ((0 : Int) < ord)) (PreH9 : (ord <= phi)) (PreH10 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def order_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord t) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (t ≠ (0 : Int)) ”

noncomputable def order_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < modulus)) (PreH4 : ((Z.rem ord t) = (0 : Int))) (PreH5 : (x0 = x)) (PreH6 : (modulus0 = modulus)) (PreH7 : (phi0 = phi)) (PreH8 : (1 < modulus)) (PreH9 : (modulus <= 100000000000000)) (PreH10 : (1 < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def order_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ (t ≠ (0 : Int)) ”

noncomputable def order_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus ≠ 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 10000001) ” &&
  “ ((0 : Int) < phi) ” &&
  “ (phi <= phi) ” &&
  “ ((0 : Int) < phi) ” &&
  “ (phi <= phi) ” &&
  “ (OrderTrialStateEx x modulus phi 2 phi phi) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus ≠ 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 2 phi0 phi0) ” &&
  “ ((0 : Int) < phi0) ” &&
  “ ((0 : Int) < phi0) ” &&
  “ (1 < modulus0) ”
  &&  emp
)

noncomputable def order_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus ≠ 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  (OrderTrialStateEx x0 modulus0 phi0 2 phi0 phi0)

noncomputable def order_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus ≠ 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  ((0 : Int) < phi0)

noncomputable def order_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus ≠ 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  ((0 : Int) < phi0)

noncomputable def order_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus ≠ 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  (1 < modulus0)

noncomputable def order_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= q) ” &&
  “ (q <= 10000000) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderFactorStateEx x modulus phi q t ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderFactorStateEx x0 modulus0 phi0 q t ord) ” &&
  “ (q <= 10000000) ”
  &&  emp
)

noncomputable def order_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  (OrderFactorStateEx x0 modulus0 phi0 q t ord)

noncomputable def order_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  (q <= 10000000)

noncomputable def order_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= q) ” &&
  “ (q <= 10000000) ” &&
  “ ((0 : Int) < (Z.quot t q)) ” &&
  “ ((Z.quot t q) <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderFactorStateEx x modulus phi q (Z.quot t q) ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderFactorStateEx x0 modulus0 phi0 q (Z.quot t q) ord) ” &&
  “ ((Z.quot t q) <= phi0) ” &&
  “ ((0 : Int) < (Z.quot t q)) ”
  &&  emp
)

noncomputable def order_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  (OrderFactorStateEx x0 modulus0 phi0 q (Z.quot t q) ord)

noncomputable def order_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  ((Z.quot t q) <= phi0)

noncomputable def order_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  ((0 : Int) < (Z.quot t q))

noncomputable def order_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= q) ” &&
  “ (q <= 10000000) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderStripStateEx x modulus phi q t ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderStripStateEx x0 modulus0 phi0 q t ord) ”
  &&  emp
)

noncomputable def order_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord)) ,
  (OrderStripStateEx x0 modulus0 phi0 q t ord)

noncomputable def order_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= q) ” &&
  “ (q <= 10000000) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < (Z.quot ord q)) ” &&
  “ ((Z.quot ord q) <= phi) ” &&
  “ (OrderStripStateEx x modulus phi q t (Z.quot ord q)) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderStripStateEx x0 modulus0 phi0 q t (Z.quot ord q)) ” &&
  “ ((Z.quot ord q) <= phi0) ” &&
  “ ((0 : Int) < (Z.quot ord q)) ”
  &&  emp
)

noncomputable def order_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  (OrderStripStateEx x0 modulus0 phi0 q t (Z.quot ord q))

noncomputable def order_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((Z.quot ord q) <= phi0)

noncomputable def order_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((0 : Int) < (Z.quot ord q))

noncomputable def order_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord q) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= (q + 1)) ” &&
  “ ((q + 1) <= 10000001) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderTrialStateEx x modulus phi (q + 1) t ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord q) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 (q + 1) t ord) ”
  &&  emp
)

noncomputable def order_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord q) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord)) ,
  (OrderTrialStateEx x0 modulus0 phi0 (q + 1) t ord)

noncomputable def order_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= (q + 1)) ” &&
  “ ((q + 1) <= 10000001) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderTrialStateEx x modulus phi (q + 1) t ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 (q + 1) t ord) ”
  &&  emp
)

noncomputable def order_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord q))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord q) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : ((0 : Int) < t)) (PreH14 : (t <= phi)) (PreH15 : ((0 : Int) < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord)) ,
  (OrderTrialStateEx x0 modulus0 phi0 (q + 1) t ord)

noncomputable def order_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= (q + 1)) ” &&
  “ ((q + 1) <= 10000001) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderTrialStateEx x modulus phi (q + 1) t ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 (q + 1) t ord) ” &&
  “ ((q + 1) <= 10000001) ”
  &&  emp
)

noncomputable def order_entail_wit_6_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  (OrderTrialStateEx x0 modulus0 phi0 (q + 1) t ord)

noncomputable def order_entail_wit_6_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem t q) ≠ (0 : Int))) (PreH2 : ((q * q) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  ((q + 1) <= 10000001)

noncomputable def order_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (t > 1)) (PreH2 : ((q * q) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (1 < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderFinalStateEx x modulus phi t ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (t > 1)) (PreH2 : ((q * q) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderFinalStateEx x0 modulus0 phi0 t ord) ”
  &&  emp
)

noncomputable def order_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (t > 1)) (PreH2 : ((q * q) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  (OrderFinalStateEx x0 modulus0 phi0 t ord)

noncomputable def order_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  TT && emp 
|--
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (1 < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < (Z.quot ord t)) ” &&
  “ ((Z.quot ord t) <= phi) ” &&
  “ (OrderFinalStateEx x modulus phi t (Z.quot ord t)) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  TT && emp 
|--
  “ (OrderFinalStateEx x0 modulus0 phi0 t (Z.quot ord t)) ” &&
  “ ((Z.quot ord t) <= phi0) ” &&
  “ ((0 : Int) < (Z.quot ord t)) ”
  &&  emp
)

noncomputable def order_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  (OrderFinalStateEx x0 modulus0 phi0 t (Z.quot ord t))

noncomputable def order_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((Z.quot ord t) <= phi0)

noncomputable def order_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((0 : Int) < (Z.quot ord t))

noncomputable def order_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord t) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord t) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord) ”
  &&  emp
)

noncomputable def order_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord t) ≠ (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord)) ,
  (OrderResult x0 modulus0 ord)

noncomputable def order_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord) ”
  &&  emp
)

noncomputable def order_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (Z.rem (Z.pow (x) ((Z.quot ord t))) modulus))) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((Z.rem ord t) = (0 : Int))) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord)) ,
  (OrderResult x0 modulus0 ord)

noncomputable def order_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (t <= 1)) (PreH2 : ((q * q) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (t <= 1)) (PreH2 : ((q * q) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord) ”
  &&  emp
)

noncomputable def order_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (t <= 1)) (PreH2 : ((q * q) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : ((0 : Int) < t)) (PreH11 : (t <= phi)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord)) ,
  (OrderResult x0 modulus0 ord)

noncomputable def order_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 1) ”
  &&  emp
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  TT && emp 
|--
  “ (OrderResult x0 modulus0 1) ”
  &&  emp
)

noncomputable def order_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) ,
forall (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0)) ,
  (OrderResult x0 modulus0 1)

noncomputable def order_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((Z.quot ord q) <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.quot ord q)) ” &&
  “ (x0 <= 18446744073709551615) ” &&
  “ ((0 : Int) <= x0) ”
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (ord <= 18446744073709551615)) (PreH2 : (t <= 18446744073709551615)) (PreH3 : (q <= 18446744073709551615)) (PreH4 : (phi <= 18446744073709551615)) (PreH5 : (modulus <= 18446744073709551615)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : (ord >= (0 : Int))) (PreH8 : (t >= (0 : Int))) (PreH9 : (q >= (0 : Int))) (PreH10 : (phi >= (0 : Int))) (PreH11 : (modulus >= (0 : Int))) (PreH12 : (x >= (0 : Int))) (PreH13 : ((Z.rem ord q) = (0 : Int))) (PreH14 : (x0 = x)) (PreH15 : (modulus0 = modulus)) (PreH16 : (phi0 = phi)) (PreH17 : (1 < modulus)) (PreH18 : (modulus <= 100000000000000)) (PreH19 : (2 <= q)) (PreH20 : (q <= 10000000)) (PreH21 : ((0 : Int) < t)) (PreH22 : (t <= phi)) (PreH23 : ((0 : Int) < ord)) (PreH24 : (ord <= phi)) (PreH25 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= (Z.quot ord q)) ” &&
  “ ((Z.quot ord q) <= 100000000000000) ”
)

noncomputable def order_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (ord <= 18446744073709551615)) (PreH2 : (t <= 18446744073709551615)) (PreH3 : (q <= 18446744073709551615)) (PreH4 : (phi <= 18446744073709551615)) (PreH5 : (modulus <= 18446744073709551615)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : (ord >= (0 : Int))) (PreH8 : (t >= (0 : Int))) (PreH9 : (q >= (0 : Int))) (PreH10 : (phi >= (0 : Int))) (PreH11 : (modulus >= (0 : Int))) (PreH12 : (x >= (0 : Int))) (PreH13 : ((Z.rem ord q) = (0 : Int))) (PreH14 : (x0 = x)) (PreH15 : (modulus0 = modulus)) (PreH16 : (phi0 = phi)) (PreH17 : (1 < modulus)) (PreH18 : (modulus <= 100000000000000)) (PreH19 : (2 <= q)) (PreH20 : (q <= 10000000)) (PreH21 : ((0 : Int) < t)) (PreH22 : (t <= phi)) (PreH23 : ((0 : Int) < ord)) (PreH24 : (ord <= phi)) (PreH25 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= (Z.quot ord q)) ”

noncomputable def order_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (ord <= 18446744073709551615)) (PreH2 : (t <= 18446744073709551615)) (PreH3 : (q <= 18446744073709551615)) (PreH4 : (phi <= 18446744073709551615)) (PreH5 : (modulus <= 18446744073709551615)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : (ord >= (0 : Int))) (PreH8 : (t >= (0 : Int))) (PreH9 : (q >= (0 : Int))) (PreH10 : (phi >= (0 : Int))) (PreH11 : (modulus >= (0 : Int))) (PreH12 : (x >= (0 : Int))) (PreH13 : ((Z.rem ord q) = (0 : Int))) (PreH14 : (x0 = x)) (PreH15 : (modulus0 = modulus)) (PreH16 : (phi0 = phi)) (PreH17 : (1 < modulus)) (PreH18 : (modulus <= 100000000000000)) (PreH19 : (2 <= q)) (PreH20 : (q <= 10000000)) (PreH21 : ((0 : Int) < t)) (PreH22 : (t <= phi)) (PreH23 : ((0 : Int) < ord)) (PreH24 : (ord <= phi)) (PreH25 : (OrderStripStateEx x modulus phi q t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "q" ) )) # UInt64 |-> (q))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((Z.quot ord q) <= 100000000000000) ”

noncomputable def order_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (q : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord q) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : ((0 : Int) < t)) (PreH10 : (t <= phi)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord)) ,
  TT && emp 
|--
  “ (x = x) ” &&
  “ ((Z.quot ord q) = (Z.quot ord q)) ” &&
  “ (modulus = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (Z.quot ord q)) ” &&
  “ ((Z.quot ord q) <= 100000000000000) ” &&
  “ ((Z.rem ord q) = (0 : Int)) ” &&
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (2 <= q) ” &&
  “ (q <= 10000000) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderStripStateEx x modulus phi q t ord) ”
  &&  emp

noncomputable def order_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  order_partial_solve_wit_1_pure (programVariables := programVariables) -> order_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def order_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord t) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((Z.quot ord t) <= 100000000000000) ” &&
  “ ((0 : Int) <= (Z.quot ord t)) ” &&
  “ (x0 <= 18446744073709551615) ” &&
  “ ((0 : Int) <= x0) ”
) ∨
(
forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (ord <= 18446744073709551615)) (PreH2 : (t <= 18446744073709551615)) (PreH3 : (phi <= 18446744073709551615)) (PreH4 : (modulus <= 18446744073709551615)) (PreH5 : (x <= 18446744073709551615)) (PreH6 : (ord >= (0 : Int))) (PreH7 : (t >= (0 : Int))) (PreH8 : (phi >= (0 : Int))) (PreH9 : (modulus >= (0 : Int))) (PreH10 : (x >= (0 : Int))) (PreH11 : ((Z.rem ord t) = (0 : Int))) (PreH12 : (x0 = x)) (PreH13 : (modulus0 = modulus)) (PreH14 : (phi0 = phi)) (PreH15 : (1 < modulus)) (PreH16 : (modulus <= 100000000000000)) (PreH17 : (1 < t)) (PreH18 : (t <= phi)) (PreH19 : ((0 : Int) < ord)) (PreH20 : (ord <= phi)) (PreH21 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= (Z.quot ord t)) ” &&
  “ ((Z.quot ord t) <= 100000000000000) ”
)

noncomputable def order_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (ord <= 18446744073709551615)) (PreH2 : (t <= 18446744073709551615)) (PreH3 : (phi <= 18446744073709551615)) (PreH4 : (modulus <= 18446744073709551615)) (PreH5 : (x <= 18446744073709551615)) (PreH6 : (ord >= (0 : Int))) (PreH7 : (t >= (0 : Int))) (PreH8 : (phi >= (0 : Int))) (PreH9 : (modulus >= (0 : Int))) (PreH10 : (x >= (0 : Int))) (PreH11 : ((Z.rem ord t) = (0 : Int))) (PreH12 : (x0 = x)) (PreH13 : (modulus0 = modulus)) (PreH14 : (phi0 = phi)) (PreH15 : (1 < modulus)) (PreH16 : (modulus <= 100000000000000)) (PreH17 : (1 < t)) (PreH18 : (t <= phi)) (PreH19 : ((0 : Int) < ord)) (PreH20 : (ord <= phi)) (PreH21 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((0 : Int) <= (Z.quot ord t)) ”

noncomputable def order_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : (ord <= 18446744073709551615)) (PreH2 : (t <= 18446744073709551615)) (PreH3 : (phi <= 18446744073709551615)) (PreH4 : (modulus <= 18446744073709551615)) (PreH5 : (x <= 18446744073709551615)) (PreH6 : (ord >= (0 : Int))) (PreH7 : (t >= (0 : Int))) (PreH8 : (phi >= (0 : Int))) (PreH9 : (modulus >= (0 : Int))) (PreH10 : (x >= (0 : Int))) (PreH11 : ((Z.rem ord t) = (0 : Int))) (PreH12 : (x0 = x)) (PreH13 : (modulus0 = modulus)) (PreH14 : (phi0 = phi)) (PreH15 : (1 < modulus)) (PreH16 : (modulus <= 100000000000000)) (PreH17 : (1 < t)) (PreH18 : (t <= phi)) (PreH19 : ((0 : Int) < ord)) (PreH20 : (ord <= phi)) (PreH21 : (OrderFinalStateEx x modulus phi t ord)) ,
  ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "modulus" ) )) # UInt64 |-> (modulus))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "t" ) )) # UInt64 |-> (t))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
|--
  “ ((Z.quot ord t) <= 100000000000000) ”

noncomputable def order_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x0 : Int) (modulus0 : Int) (phi0 : Int) (x : Int) (modulus : Int) (phi : Int) (t : Int) (ord : Int) ,
forall (PreH1 : ((Z.rem ord t) = (0 : Int))) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord)) ,
  TT && emp 
|--
  “ (x = x) ” &&
  “ ((Z.quot ord t) = (Z.quot ord t)) ” &&
  “ (modulus = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (Z.quot ord t)) ” &&
  “ ((Z.quot ord t) <= 100000000000000) ” &&
  “ ((Z.rem ord t) = (0 : Int)) ” &&
  “ (x0 = x) ” &&
  “ (modulus0 = modulus) ” &&
  “ (phi0 = phi) ” &&
  “ (1 < modulus) ” &&
  “ (modulus <= 100000000000000) ” &&
  “ (1 < t) ” &&
  “ (t <= phi) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ord <= phi) ” &&
  “ (OrderFinalStateEx x modulus phi t ord) ”
  &&  emp

noncomputable def order_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  order_partial_solve_wit_2_pure (programVariables := programVariables) -> order_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def walk_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (i = factor_count)) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value)) (PreH7 : (WalkMachineBounds m d phi ord)) (PreH8 : ((0 : Int) < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values)) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value)) (PreH8 : (WalkMachineBounds m d phi ord)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
|--
  “ (ord ≠ (0 : Int)) ”

noncomputable def walk_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def walk_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  ((( &( "ph" ) )) # UInt64 |->_)
  ** ((( &( "pk" ) )) # UInt64 |-> (1))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** ((( &( "p" ) )) # UInt64 |-> ((Znth (i - (0 : Int)) pr_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  ((( &( "pk" ) )) # UInt64 |->_)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** ((( &( "p" ) )) # UInt64 |-> ((Znth (i - (0 : Int)) pr_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  ((( &( "e" ) )) # UInt64 |->_)
  ** ((( &( "ph" ) )) # UInt64 |-> (1))
  ** ((( &( "pk" ) )) # UInt64 |-> (1))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** ((( &( "p" ) )) # UInt64 |-> ((Znth (i - (0 : Int)) pr_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH8 : (p = (Znth i pr_values (0 : Int)))) (PreH9 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> ((unsigned_last_nbits ((pk * p)) (64))))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> ((unsigned_last_nbits ((pk * p)) (64))))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH9 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "o" ) )) # UInt64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (pk ≠ (0 : Int)) ”
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH9 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "o" ) )) # UInt64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (pk ≠ (0 : Int)) ”
)

noncomputable def walk_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH9 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "o" ) )) # UInt64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (pk ≠ (0 : Int)) ”

noncomputable def walk_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (g ≠ (0 : Int)) ”

noncomputable def walk_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def walk_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64)))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def walk_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (i ≠ factor_count)) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value)) (PreH7 : (WalkMachineBounds m d phi ord)) (PreH8 : ((0 : Int) < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values)) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
|--
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d))) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (i ≠ factor_count)) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value)) (PreH7 : (WalkMachineBounds m d phi ord)) (PreH8 : ((0 : Int) < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values)) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  TT && emp 
|--
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord) ”
  &&  emp
)

noncomputable def walk_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (i ≠ factor_count)) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value)) (PreH7 : (WalkMachineBounds m d phi ord)) (PreH8 : ((0 : Int) < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values)) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))

noncomputable def walk_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (i ≠ factor_count)) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value)) (PreH7 : (WalkMachineBounds m d phi ord)) (PreH8 : ((0 : Int) < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values)) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord)

noncomputable def walk_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))
|--
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d))) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))) ,
  TT && emp 
|--
  “ (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1) ”
  &&  emp
)

noncomputable def walk_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))) ,
  (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)

noncomputable def walk_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))
|--
  EX current : Int,
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((Znth i pe_values (0 : Int)) + 1)) ” &&
  “ ((Znth (i - (0 : Int)) pr_values (0 : Int)) = (Znth i pr_values (0 : Int))) ” &&
  “ (WalkExponentState m (Znth (i - (0 : Int)) pr_values (0 : Int)) 1 (Znth i pe_values (0 : Int)) 1 1) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current 1) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  TT && emp 
|--
  “ (WalkExponentState m (Znth (i - (0 : Int)) pr_values (0 : Int)) 1 (Znth i pe_values (0 : Int)) 1 1) ” &&
  “ ((Znth (i - (0 : Int)) pr_values (0 : Int)) = (Znth i pr_values (0 : Int))) ” &&
  “ (1 <= ((Znth i pe_values (0 : Int)) + 1)) ”
  &&  emp
)

noncomputable def walk_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  (WalkExponentState m (Znth (i - (0 : Int)) pr_values (0 : Int)) 1 (Znth i pe_values (0 : Int)) 1 1)

noncomputable def walk_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  ((Znth (i - (0 : Int)) pr_values (0 : Int)) = (Znth i pr_values (0 : Int)))

noncomputable def walk_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  (1 <= ((Znth i pe_values (0 : Int)) + 1))

noncomputable def walk_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  EX current_2 : Int,
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= e) ” &&
  “ (e <= (Znth i pe_values (0 : Int))) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((p - 1)) (64))) ” &&
  “ (OrderInput (Z.rem x_value (unsigned_last_nbits ((pk * p)) (64))) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((p - 1)) (64))) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 e) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current_2))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  TT && emp 
|--
  “ (OrderInput (Z.rem x_value (unsigned_last_nbits ((pk * p)) (64))) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((p - 1)) (64))) ” &&
  “ (WalkExponentState m p (1 + 1) (Znth i pe_values (0 : Int)) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((p - 1)) (64))) ” &&
  “ (1 <= (Znth i pe_values (0 : Int))) ”
  &&  emp
)

noncomputable def walk_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (OrderInput (Z.rem x_value (unsigned_last_nbits ((pk * p)) (64))) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((p - 1)) (64)))

noncomputable def walk_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (WalkExponentState m p (1 + 1) (Znth i pe_values (0 : Int)) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((p - 1)) (64)))

noncomputable def walk_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (1 <= (Znth i pe_values (0 : Int)))

noncomputable def walk_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e ≠ 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  EX current_2 : Int,
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= e) ” &&
  “ (e <= (Znth i pe_values (0 : Int))) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((ph * p)) (64))) ” &&
  “ (OrderInput (Z.rem x_value (unsigned_last_nbits ((pk * p)) (64))) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((ph * p)) (64))) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 e) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current_2))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e ≠ 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  TT && emp 
|--
  “ (OrderInput (Z.rem x_value (unsigned_last_nbits ((pk * p)) (64))) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((ph * p)) (64))) ” &&
  “ (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((ph * p)) (64))) ” &&
  “ (e <= (Znth i pe_values (0 : Int))) ”
  &&  emp
)

noncomputable def walk_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e ≠ 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (OrderInput (Z.rem x_value (unsigned_last_nbits ((pk * p)) (64))) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((ph * p)) (64)))

noncomputable def walk_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e ≠ 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) (unsigned_last_nbits ((pk * p)) (64)) (unsigned_last_nbits ((ph * p)) (64)))

noncomputable def walk_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e ≠ 1)) (PreH2 : (e <= (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH9 : (p = (Znth i pr_values (0 : Int)))) (PreH10 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (e <= (Znth i pe_values (0 : Int)))

noncomputable def walk_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= (ord + retval))) (PreH4 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH5 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values (0 : Int)))) (PreH11 : (p = (Znth i pr_values (0 : Int)))) (PreH12 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH13 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH14 : (WalkGlobalBounds m x_value)) (PreH15 : (WalkMachineBounds m d phi ord)) (PreH16 : ((0 : Int) < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values)) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  EX current_2 : Int,
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= e) ” &&
  “ (e <= (Znth i pe_values (0 : Int))) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ ((0 : Int) < retval_2) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph) ” &&
  “ (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval)) ” &&
  “ (PrimePowerTransition x_value d phi ord p e pk ph retval retval_2 (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval)) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval)) ” &&
  “ (WalkBudget m current_2 (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk)))) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 e) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current_2))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= (ord + retval))) (PreH4 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH5 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values (0 : Int)))) (PreH11 : (p = (Znth i pr_values (0 : Int)))) (PreH12 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH13 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH14 : (WalkGlobalBounds m x_value)) (PreH15 : (WalkMachineBounds m d phi ord)) (PreH16 : ((0 : Int) < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values)) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  TT && emp 
|--
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk)))) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval)) ” &&
  “ (PrimePowerTransition x_value d phi ord p e pk ph retval retval_2 (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval)) ” &&
  “ (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval)) ” &&
  “ ((0 : Int) < retval_2) ”
  &&  emp
)

noncomputable def walk_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= (ord + retval))) (PreH4 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH5 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values (0 : Int)))) (PreH11 : (p = (Znth i pr_values (0 : Int)))) (PreH12 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH13 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH14 : (WalkGlobalBounds m x_value)) (PreH15 : (WalkMachineBounds m d phi ord)) (PreH16 : ((0 : Int) < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values)) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))

noncomputable def walk_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= (ord + retval))) (PreH4 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH5 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values (0 : Int)))) (PreH11 : (p = (Znth i pr_values (0 : Int)))) (PreH12 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH13 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH14 : (WalkGlobalBounds m x_value)) (PreH15 : (WalkMachineBounds m d phi ord)) (PreH16 : ((0 : Int) < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values)) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval))

noncomputable def walk_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= (ord + retval))) (PreH4 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH5 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values (0 : Int)))) (PreH11 : (p = (Znth i pr_values (0 : Int)))) (PreH12 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH13 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH14 : (WalkGlobalBounds m x_value)) (PreH15 : (WalkMachineBounds m d phi ord)) (PreH16 : ((0 : Int) < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values)) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (PrimePowerTransition x_value d phi ord p e pk ph retval retval_2 (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval))

noncomputable def walk_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= (ord + retval))) (PreH4 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH5 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values (0 : Int)))) (PreH11 : (p = (Znth i pr_values (0 : Int)))) (PreH12 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH13 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH14 : (WalkGlobalBounds m x_value)) (PreH15 : (WalkMachineBounds m d phi ord)) (PreH16 : ((0 : Int) < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values)) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord retval_2) * retval))

noncomputable def walk_entail_wit_5_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= (ord + retval))) (PreH4 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH5 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values (0 : Int)))) (PreH11 : (p = (Znth i pr_values (0 : Int)))) (PreH12 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH13 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH14 : (WalkGlobalBounds m x_value)) (PreH15 : (WalkMachineBounds m d phi ord)) (PreH16 : ((0 : Int) < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values)) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((0 : Int) < retval_2)

noncomputable def walk_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64)))))))
|--
  EX current_2 : Int,
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= (unsigned_last_nbits ((e + 1)) (64))) ” &&
  “ ((unsigned_last_nbits ((e + 1)) (64)) <= ((Znth i pe_values (0 : Int)) + 1)) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ (WalkExponentState m p (unsigned_last_nbits ((e + 1)) (64)) (Znth i pe_values (0 : Int)) pk ph) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 (unsigned_last_nbits ((e + 1)) (64))) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current_2))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  TT && emp 
|--
  “ (WalkPendingState pr_values pe_values m x_value i d before (current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64))))) (unsigned_last_nbits ((e + 1)) (64))) ” &&
  “ (WalkExponentState m p (unsigned_last_nbits ((e + 1)) (64)) (Znth i pe_values (0 : Int)) pk ph) ” &&
  “ ((unsigned_last_nbits ((e + 1)) (64)) <= ((Znth i pe_values (0 : Int)) + 1)) ” &&
  “ (1 <= (unsigned_last_nbits ((e + 1)) (64))) ”
  &&  emp
)

noncomputable def walk_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (WalkPendingState pr_values pe_values m x_value i d before (current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64))))) (unsigned_last_nbits ((e + 1)) (64)))

noncomputable def walk_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (WalkExponentState m p (unsigned_last_nbits ((e + 1)) (64)) (Znth i pe_values (0 : Int)) pk ph)

noncomputable def walk_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((unsigned_last_nbits ((e + 1)) (64)) <= ((Znth i pe_values (0 : Int)) + 1))

noncomputable def walk_entail_wit_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (1 <= (unsigned_last_nbits ((e + 1)) (64)))

noncomputable def walk_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value)) (PreH8 : (WalkMachineBounds m d phi ord)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((unsigned_last_nbits ((before + (Z.quot phi ord))) (64))))
|--
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value)) (PreH8 : (WalkMachineBounds m d phi ord)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  TT && emp 
|--
  “ ((unsigned_last_nbits ((before + (Z.quot phi ord))) (64)) = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d)))) ”
  &&  emp
)

noncomputable def walk_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value)) (PreH8 : (WalkMachineBounds m d phi ord)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  ((unsigned_last_nbits ((before + (Z.quot phi ord))) (64)) = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d))))

noncomputable def walk_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (d <= 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value)) (PreH8 : (WalkMachineBounds m d phi ord)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
|--
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (d <= 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value)) (PreH8 : (WalkMachineBounds m d phi ord)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  TT && emp 
|--
  “ (before = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d)))) ”
  &&  emp
)

noncomputable def walk_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (d <= 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value)) (PreH8 : (WalkMachineBounds m d phi ord)) (PreH9 : ((0 : Int) < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ,
  (before = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d))))

noncomputable def walk_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e > (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH8 : (p = (Znth i pr_values (0 : Int)))) (PreH9 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))))
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e > (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH8 : (p = (Znth i pr_values (0 : Int)))) (PreH9 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  TT && emp 
|--
  “ (current = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) ”
  &&  emp
)

noncomputable def walk_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (e > (Znth (i - (0 : Int)) pe_values (0 : Int)))) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH8 : (p = (Znth i pr_values (0 : Int)))) (PreH9 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (current = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d))))

noncomputable def walk_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord)) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))
|--
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= factor_count) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) d phi ord) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d))) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (before))

noncomputable def walk_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value)) (PreH6 : (WalkMachineBounds m d phi ord)) (PreH7 : ((0 : Int) < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values)) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)))) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))
|--
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d))) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d))) 1) ”
  &&  (((( &( "pr" ) ) + (i * sizeof(UINT64)))) # UInt64 |-> ((Znth (i - (0 : Int)) pr_values (0 : Int))))
  ** (uint64Array.missing_i ( &( "pr" ) ) i (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> ((before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) (d)))))

noncomputable def walk_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= ((Znth i pe_values (0 : Int)) + 1))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= e) ” &&
  “ (e <= ((Znth i pe_values (0 : Int)) + 1)) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ (WalkExponentState m p e (Znth i pe_values (0 : Int)) pk ph) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current e) ”
  &&  (((( &( "pe" ) ) + (i * sizeof(UINT64)))) # UInt64 |-> ((Znth (i - (0 : Int)) pe_values (0 : Int))))
  ** (uint64Array.missing_i ( &( "pe" ) ) i (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))

noncomputable def walk_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH9 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "o" ) )) # UInt64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (pk <= 100000000000000) ”
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (pk <= 18446744073709551615)) (PreH4 : (ph <= 18446744073709551615)) (PreH5 : (p <= 18446744073709551615)) (PreH6 : (e <= 18446744073709551615)) (PreH7 : (ord <= 18446744073709551615)) (PreH8 : (phi <= 18446744073709551615)) (PreH9 : (d <= 18446744073709551615)) (PreH10 : (current >= (0 : Int))) (PreH11 : (x_value >= (0 : Int))) (PreH12 : (pk >= (0 : Int))) (PreH13 : (ph >= (0 : Int))) (PreH14 : (p >= (0 : Int))) (PreH15 : (e >= (0 : Int))) (PreH16 : (ord >= (0 : Int))) (PreH17 : (phi >= (0 : Int))) (PreH18 : (d >= (0 : Int))) (PreH19 : (factor_count <= INT_MAX)) (PreH20 : (i <= INT_MAX)) (PreH21 : (factor_count >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH24 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < factor_count)) (PreH27 : (1 <= e)) (PreH28 : (e <= (Znth i pe_values (0 : Int)))) (PreH29 : (p = (Znth i pr_values (0 : Int)))) (PreH30 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH31 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH32 : (WalkGlobalBounds m x_value)) (PreH33 : (WalkMachineBounds m d phi ord)) (PreH34 : ((0 : Int) < ord)) (PreH35 : (ValidFactorTable m pr_values pe_values)) (PreH36 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH37 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "o" ) )) # UInt64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (pk <= 100000000000000) ”
)

noncomputable def walk_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (pk <= 18446744073709551615)) (PreH4 : (ph <= 18446744073709551615)) (PreH5 : (p <= 18446744073709551615)) (PreH6 : (e <= 18446744073709551615)) (PreH7 : (ord <= 18446744073709551615)) (PreH8 : (phi <= 18446744073709551615)) (PreH9 : (d <= 18446744073709551615)) (PreH10 : (current >= (0 : Int))) (PreH11 : (x_value >= (0 : Int))) (PreH12 : (pk >= (0 : Int))) (PreH13 : (ph >= (0 : Int))) (PreH14 : (p >= (0 : Int))) (PreH15 : (e >= (0 : Int))) (PreH16 : (ord >= (0 : Int))) (PreH17 : (phi >= (0 : Int))) (PreH18 : (d >= (0 : Int))) (PreH19 : (factor_count <= INT_MAX)) (PreH20 : (i <= INT_MAX)) (PreH21 : (factor_count >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH24 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < factor_count)) (PreH27 : (1 <= e)) (PreH28 : (e <= (Znth i pe_values (0 : Int)))) (PreH29 : (p = (Znth i pr_values (0 : Int)))) (PreH30 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH31 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH32 : (WalkGlobalBounds m x_value)) (PreH33 : (WalkMachineBounds m d phi ord)) (PreH34 : ((0 : Int) < ord)) (PreH35 : (ValidFactorTable m pr_values pe_values)) (PreH36 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH37 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "o" ) )) # UInt64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (pk <= 100000000000000) ”

noncomputable def walk_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH9 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH10 : (WalkGlobalBounds m x_value)) (PreH11 : (WalkMachineBounds m d phi ord)) (PreH12 : ((0 : Int) < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values)) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ ((Z.rem x_value pk) = (Z.rem x_value pk)) ” &&
  “ (pk = pk) ” &&
  “ (ph = ph) ” &&
  “ (pk <= 100000000000000) ” &&
  “ (OrderInput (Z.rem x_value pk) pk ph) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= e) ” &&
  “ (e <= (Znth i pe_values (0 : Int))) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph) ” &&
  “ (OrderInput (Z.rem x_value pk) pk ph) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current e) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))

noncomputable def walk_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  walk_partial_solve_wit_4_pure (programVariables := programVariables) -> walk_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def walk_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) ,
forall (PreH1 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= (Znth i pe_values (0 : Int)))) (PreH8 : (p = (Znth i pr_values (0 : Int)))) (PreH9 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH10 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "g" ) )) # UInt64 |->_)
  ** ((( &( "o" ) )) # UInt64 |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (retval <= 100000000000000) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (ord <= 100000000000000) ”
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (pk <= 18446744073709551615)) (PreH4 : (ph <= 18446744073709551615)) (PreH5 : (p <= 18446744073709551615)) (PreH6 : (e <= 18446744073709551615)) (PreH7 : (ord <= 18446744073709551615)) (PreH8 : (phi <= 18446744073709551615)) (PreH9 : (d <= 18446744073709551615)) (PreH10 : (retval <= 18446744073709551615)) (PreH11 : (current >= (0 : Int))) (PreH12 : (x_value >= (0 : Int))) (PreH13 : (pk >= (0 : Int))) (PreH14 : (ph >= (0 : Int))) (PreH15 : (p >= (0 : Int))) (PreH16 : (e >= (0 : Int))) (PreH17 : (ord >= (0 : Int))) (PreH18 : (phi >= (0 : Int))) (PreH19 : (d >= (0 : Int))) (PreH20 : (retval >= (0 : Int))) (PreH21 : (factor_count <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (factor_count >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH26 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH27 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i < factor_count)) (PreH30 : (1 <= e)) (PreH31 : (e <= (Znth i pe_values (0 : Int)))) (PreH32 : (p = (Znth i pr_values (0 : Int)))) (PreH33 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH34 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "g" ) )) # UInt64 |->_)
  ** ((( &( "o" ) )) # UInt64 |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (ord <= 100000000000000) ” &&
  “ (retval <= 100000000000000) ”
)

noncomputable def walk_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (pk <= 18446744073709551615)) (PreH4 : (ph <= 18446744073709551615)) (PreH5 : (p <= 18446744073709551615)) (PreH6 : (e <= 18446744073709551615)) (PreH7 : (ord <= 18446744073709551615)) (PreH8 : (phi <= 18446744073709551615)) (PreH9 : (d <= 18446744073709551615)) (PreH10 : (retval <= 18446744073709551615)) (PreH11 : (current >= (0 : Int))) (PreH12 : (x_value >= (0 : Int))) (PreH13 : (pk >= (0 : Int))) (PreH14 : (ph >= (0 : Int))) (PreH15 : (p >= (0 : Int))) (PreH16 : (e >= (0 : Int))) (PreH17 : (ord >= (0 : Int))) (PreH18 : (phi >= (0 : Int))) (PreH19 : (d >= (0 : Int))) (PreH20 : (retval >= (0 : Int))) (PreH21 : (factor_count <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (factor_count >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH26 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH27 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i < factor_count)) (PreH30 : (1 <= e)) (PreH31 : (e <= (Znth i pe_values (0 : Int)))) (PreH32 : (p = (Znth i pr_values (0 : Int)))) (PreH33 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH34 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "g" ) )) # UInt64 |->_)
  ** ((( &( "o" ) )) # UInt64 |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (ord <= 100000000000000) ”

noncomputable def walk_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (pk <= 18446744073709551615)) (PreH4 : (ph <= 18446744073709551615)) (PreH5 : (p <= 18446744073709551615)) (PreH6 : (e <= 18446744073709551615)) (PreH7 : (ord <= 18446744073709551615)) (PreH8 : (phi <= 18446744073709551615)) (PreH9 : (d <= 18446744073709551615)) (PreH10 : (retval <= 18446744073709551615)) (PreH11 : (current >= (0 : Int))) (PreH12 : (x_value >= (0 : Int))) (PreH13 : (pk >= (0 : Int))) (PreH14 : (ph >= (0 : Int))) (PreH15 : (p >= (0 : Int))) (PreH16 : (e >= (0 : Int))) (PreH17 : (ord >= (0 : Int))) (PreH18 : (phi >= (0 : Int))) (PreH19 : (d >= (0 : Int))) (PreH20 : (retval >= (0 : Int))) (PreH21 : (factor_count <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (factor_count >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH26 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH27 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i < factor_count)) (PreH30 : (1 <= e)) (PreH31 : (e <= (Znth i pe_values (0 : Int)))) (PreH32 : (p = (Znth i pr_values (0 : Int)))) (PreH33 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH34 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "g" ) )) # UInt64 |->_)
  ** ((( &( "o" ) )) # UInt64 |-> (retval))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (retval <= 100000000000000) ”

noncomputable def walk_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (ph : Int) (pk : Int) (retval : Int) ,
forall (PreH1 : (OrderResult (Z.rem x_value pk) pk retval)) (PreH2 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= (Znth i pe_values (0 : Int)))) (PreH8 : (p = (Znth i pr_values (0 : Int)))) (PreH9 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH10 : (OrderInput (Z.rem x_value pk) pk ph)) (PreH11 : (WalkGlobalBounds m x_value)) (PreH12 : (WalkMachineBounds m d phi ord)) (PreH13 : ((0 : Int) < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values)) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (ord = ord) ” &&
  “ (retval = retval) ” &&
  “ ((0 : Int) <= ord) ” &&
  “ (ord <= 100000000000000) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 100000000000000) ” &&
  “ (OrderResult (Z.rem x_value pk) pk retval) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= e) ” &&
  “ (e <= (Znth i pe_values (0 : Int))) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph) ” &&
  “ (OrderInput (Z.rem x_value pk) pk ph) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current e) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))

noncomputable def walk_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  walk_partial_solve_wit_5_pure (programVariables := programVariables) -> walk_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def walk_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64))))) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ ((0 : Int) < (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ”
) ∨
(
forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (o <= 18446744073709551615)) (PreH4 : (pk <= 18446744073709551615)) (PreH5 : (ph <= 18446744073709551615)) (PreH6 : (g <= 18446744073709551615)) (PreH7 : (p <= 18446744073709551615)) (PreH8 : (e <= 18446744073709551615)) (PreH9 : (ord <= 18446744073709551615)) (PreH10 : (phi <= 18446744073709551615)) (PreH11 : (d <= 18446744073709551615)) (PreH12 : (current >= (0 : Int))) (PreH13 : (x_value >= (0 : Int))) (PreH14 : (o >= (0 : Int))) (PreH15 : (pk >= (0 : Int))) (PreH16 : (ph >= (0 : Int))) (PreH17 : (g >= (0 : Int))) (PreH18 : (p >= (0 : Int))) (PreH19 : (e >= (0 : Int))) (PreH20 : (ord >= (0 : Int))) (PreH21 : (phi >= (0 : Int))) (PreH22 : (d >= (0 : Int))) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values (0 : Int)))) (PreH33 : (p = (Znth i pr_values (0 : Int)))) (PreH34 : ((0 : Int) < g)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH41 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ ((0 : Int) < (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64))))) ”
)

noncomputable def walk_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (o <= 18446744073709551615)) (PreH4 : (pk <= 18446744073709551615)) (PreH5 : (ph <= 18446744073709551615)) (PreH6 : (g <= 18446744073709551615)) (PreH7 : (p <= 18446744073709551615)) (PreH8 : (e <= 18446744073709551615)) (PreH9 : (ord <= 18446744073709551615)) (PreH10 : (phi <= 18446744073709551615)) (PreH11 : (d <= 18446744073709551615)) (PreH12 : (current >= (0 : Int))) (PreH13 : (x_value >= (0 : Int))) (PreH14 : (o >= (0 : Int))) (PreH15 : (pk >= (0 : Int))) (PreH16 : (ph >= (0 : Int))) (PreH17 : (g >= (0 : Int))) (PreH18 : (p >= (0 : Int))) (PreH19 : (e >= (0 : Int))) (PreH20 : (ord >= (0 : Int))) (PreH21 : (phi >= (0 : Int))) (PreH22 : (d >= (0 : Int))) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values (0 : Int)))) (PreH33 : (p = (Znth i pr_values (0 : Int)))) (PreH34 : ((0 : Int) < g)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH41 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ”

noncomputable def walk_partial_solve_wit_6_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (o <= 18446744073709551615)) (PreH4 : (pk <= 18446744073709551615)) (PreH5 : (ph <= 18446744073709551615)) (PreH6 : (g <= 18446744073709551615)) (PreH7 : (p <= 18446744073709551615)) (PreH8 : (e <= 18446744073709551615)) (PreH9 : (ord <= 18446744073709551615)) (PreH10 : (phi <= 18446744073709551615)) (PreH11 : (d <= 18446744073709551615)) (PreH12 : (current >= (0 : Int))) (PreH13 : (x_value >= (0 : Int))) (PreH14 : (o >= (0 : Int))) (PreH15 : (pk >= (0 : Int))) (PreH16 : (ph >= (0 : Int))) (PreH17 : (g >= (0 : Int))) (PreH18 : (p >= (0 : Int))) (PreH19 : (e >= (0 : Int))) (PreH20 : (ord >= (0 : Int))) (PreH21 : (phi >= (0 : Int))) (PreH22 : (d >= (0 : Int))) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values (0 : Int)))) (PreH33 : (p = (Znth i pr_values (0 : Int)))) (PreH34 : ((0 : Int) < g)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH41 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ ((0 : Int) < (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ”

noncomputable def walk_partial_solve_wit_6_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (o <= 18446744073709551615)) (PreH4 : (pk <= 18446744073709551615)) (PreH5 : (ph <= 18446744073709551615)) (PreH6 : (g <= 18446744073709551615)) (PreH7 : (p <= 18446744073709551615)) (PreH8 : (e <= 18446744073709551615)) (PreH9 : (ord <= 18446744073709551615)) (PreH10 : (phi <= 18446744073709551615)) (PreH11 : (d <= 18446744073709551615)) (PreH12 : (current >= (0 : Int))) (PreH13 : (x_value >= (0 : Int))) (PreH14 : (o >= (0 : Int))) (PreH15 : (pk >= (0 : Int))) (PreH16 : (ph >= (0 : Int))) (PreH17 : (g >= (0 : Int))) (PreH18 : (p >= (0 : Int))) (PreH19 : (e >= (0 : Int))) (PreH20 : (ord >= (0 : Int))) (PreH21 : (phi >= (0 : Int))) (PreH22 : (d >= (0 : Int))) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values (0 : Int)))) (PreH33 : (p = (Znth i pr_values (0 : Int)))) (PreH34 : ((0 : Int) < g)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH41 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (PrefixChoice pr_values pe_values x_value (i + 1) (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ”

noncomputable def walk_partial_solve_wit_6_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (current <= 18446744073709551615)) (PreH2 : (x_value <= 18446744073709551615)) (PreH3 : (o <= 18446744073709551615)) (PreH4 : (pk <= 18446744073709551615)) (PreH5 : (ph <= 18446744073709551615)) (PreH6 : (g <= 18446744073709551615)) (PreH7 : (p <= 18446744073709551615)) (PreH8 : (e <= 18446744073709551615)) (PreH9 : (ord <= 18446744073709551615)) (PreH10 : (phi <= 18446744073709551615)) (PreH11 : (d <= 18446744073709551615)) (PreH12 : (current >= (0 : Int))) (PreH13 : (x_value >= (0 : Int))) (PreH14 : (o >= (0 : Int))) (PreH15 : (pk >= (0 : Int))) (PreH16 : (ph >= (0 : Int))) (PreH17 : (g >= (0 : Int))) (PreH18 : (p >= (0 : Int))) (PreH19 : (e >= (0 : Int))) (PreH20 : (ord >= (0 : Int))) (PreH21 : (phi >= (0 : Int))) (PreH22 : (d >= (0 : Int))) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values (0 : Int)))) (PreH33 : (p = (Znth i pr_values (0 : Int)))) (PreH34 : ((0 : Int) < g)) (PreH35 : (WalkGlobalBounds m x_value)) (PreH36 : (WalkMachineBounds m d phi ord)) (PreH37 : ((0 : Int) < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values)) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH40 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH41 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # UInt64 |-> (d))
  ** ((( &( "phi" ) )) # UInt64 |-> (phi))
  ** ((( &( "ord" ) )) # UInt64 |-> (ord))
  ** ((( &( "e" ) )) # UInt64 |-> (e))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** ((( &( "g" ) )) # UInt64 |-> (g))
  ** ((( &( "ph" ) )) # UInt64 |-> (ph))
  ** ((( &( "pk" ) )) # UInt64 |-> (pk))
  ** ((( &( "o" ) )) # UInt64 |-> (o))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64))))) ”

noncomputable def walk_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x_value : Int) (factor_count : Int) (before : Int) (pr_values : (List Int)) (pe_values : (List Int)) (i : Int) (d : Int) (phi : Int) (ord : Int) (current : Int) (e : Int) (p : Int) (g : Int) (ph : Int) (pk : Int) (o : Int) ,
forall (PreH1 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values (0 : Int)))) (PreH7 : (p = (Znth i pr_values (0 : Int)))) (PreH8 : ((0 : Int) < g)) (PreH9 : (WalkGlobalBounds m x_value)) (PreH10 : (WalkMachineBounds m d phi ord)) (PreH11 : ((0 : Int) < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values)) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord)) (PreH14 : (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph)) (PreH15 : (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o))) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk))))) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))
|--
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= factor_count) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ ((0 : Int) < (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) (unsigned_last_nbits ((d * pk)) (64)) (unsigned_last_nbits ((phi * ph)) (64)) (unsigned_last_nbits (((Z.quot ord g) * o)) (64))) ” &&
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((unsigned_last_nbits ((d * pk)) (64))))) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < factor_count) ” &&
  “ (1 <= e) ” &&
  “ (e <= (Znth i pe_values (0 : Int))) ” &&
  “ (p = (Znth i pr_values (0 : Int))) ” &&
  “ ((0 : Int) < g) ” &&
  “ (WalkGlobalBounds m x_value) ” &&
  “ (WalkMachineBounds m d phi ord) ” &&
  “ ((0 : Int) < ord) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x_value i d phi ord) ” &&
  “ (WalkExponentState m p (e + 1) (Znth i pe_values (0 : Int)) pk ph) ” &&
  “ (WalkMachineBounds m (d * pk) (phi * ph) ((Z.quot ord g) * o)) ” &&
  “ (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk) (phi * ph) ((Z.quot ord g) * o)) ” &&
  “ (PrefixChoice pr_values pe_values x_value (i + 1) (d * pk) (phi * ph) ((Z.quot ord g) * o)) ” &&
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1)) ((d * pk)))) ” &&
  “ (WalkPendingState pr_values pe_values m x_value i d before current e) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x_value))
  ** ((( &( "total_" ) )) # UInt64 |-> (current))

noncomputable def walk_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  walk_partial_solve_wit_6_pure (programVariables := programVariables) -> walk_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) ,
  ((( &( "t" ) )) # UInt64 |-> (m))
  ** ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.undef_full ( &( "pr" ) ) 64)
  ** (uint64Array.undef_full ( &( "pe" ) ) 64)
  ** ((( &( "nf" ) )) # Int |->_)
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) ,
  ((( &( "p" ) )) # UInt64 |->_)
  ** ((( &( "t" ) )) # UInt64 |-> (m))
  ** ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.undef_full ( &( "pr" ) ) 64)
  ** (uint64Array.undef_full ( &( "pe" ) ) 64)
  ** ((( &( "nf" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((p * p) <= remainder)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000001)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) < remainder)) (PreH14 : (remainder <= m)) (PreH15 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((p * p) <= remainder)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000001)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) < remainder)) (PreH14 : (remainder <= m)) (PreH15 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (p :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : (2 <= p)) (PreH7 : (p <= 10000000)) (PreH8 : ((0 : Int) <= factor_count)) (PreH9 : (factor_count < 64)) (PreH10 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH11 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH12 : ((0 : Int) <= exponent)) (PreH13 : (exponent <= 47)) (PreH14 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : (2 <= p)) (PreH7 : (p <= 10000000)) (PreH8 : ((0 : Int) <= factor_count)) (PreH9 : (factor_count < 64)) (PreH10 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH11 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH12 : ((0 : Int) <= exponent)) (PreH13 : (exponent <= 47)) (PreH14 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> ((Z.quot remainder p)))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((factor_count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (factor_count + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> ((factor_count + 1)))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "p" ) )) # UInt64 |-> (p))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((p * p) > remainder)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000001)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) < remainder)) (PreH14 : (remainder <= m)) (PreH15 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (remainder :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) (factor_count + 1) (pe_values ++ (1 :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (remainder :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((factor_count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (factor_count + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) (factor_count + 1) (pe_values ++ (1 :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (remainder :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (accumulator : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH12 : (CycleAnswer m x accumulator)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> (accumulator))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) ,
  (uint64Array.undef_full ( &( "pr" ) ) 64)
  ** (uint64Array.undef_full ( &( "pe" ) ) 64)
  ** ((( &( "nf" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count : Int, EX pr_values : (List Int), EX pe_values : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 10000001) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count < 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) < m) ” &&
  “ (m <= m) ” &&
  “ (FactorMachineTrialState m 2 m pr_values pe_values) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) ,
  TT && emp 
|--
  “ (FactorMachineTrialState m 2 m (@List.nil Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) ,
  (FactorMachineTrialState m 2 m (@List.nil Int) (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) (factor_count + 1) (pe_values ++ ((0 : Int) :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (p :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count_2 : Int, EX original_remainder : Int, EX exponent : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000000) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 < 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ ((0 : Int) <= exponent) ” &&
  “ (exponent <= 47) ” &&
  “ (FactorMachineAtPrime m p original_remainder remainder exponent pr_values_2 pe_values_2) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count_2 (factor_count_2 + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count_2 + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count_2 (factor_count_2 + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count_2 + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  TT && emp 
|--
  EX original_remainder : Int,
  “ (((@Zlength Int) (pr_values)) = (((@Zlength Int) (pr_values)) - (0 : Int))) ” &&
  “ (((@Zlength Int) (pe_values)) = (((@Zlength Int) (pr_values)) - (0 : Int))) ” &&
  “ (p <= 10000000) ” &&
  “ (((@Zlength Int) (pr_values)) = ((@Zlength Int) (pr_values))) ” &&
  “ (((@Zlength Int) (pe_values)) = ((@Zlength Int) (pr_values))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 47) ” &&
  “ (FactorMachineAtPrime m p original_remainder remainder (0 : Int) pr_values pe_values) ”
  &&  emp
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) ((@replace_Znth Int) ((factor_count - factor_count)) ((unsigned_last_nbits (((Znth (factor_count - factor_count) (exponent :: (@List.nil Int)) (0 : Int)) + 1)) (64))) ((exponent :: (@List.nil Int)))))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count_2 : Int, EX original_remainder_2 : Int, EX exponent_2 : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000000) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 < 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ ((0 : Int) <= exponent_2) ” &&
  “ (exponent_2 <= 47) ” &&
  “ (FactorMachineAtPrime m p original_remainder_2 (Z.quot remainder p) exponent_2 pr_values_2 pe_values_2) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count_2 (factor_count_2 + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count_2 + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count_2 (factor_count_2 + 1) (exponent_2 :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count_2 + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  TT && emp 
|--
  EX original_remainder_2 : Int, EX exponent_2 : Int,
  “ (((@replace_Znth Int) ((((@Zlength Int) (pr_values)) - ((@Zlength Int) (pr_values)))) ((unsigned_last_nbits (((Znth (((@Zlength Int) (pr_values)) - ((@Zlength Int) (pr_values))) (exponent :: (@List.nil Int)) (0 : Int)) + 1)) (64))) ((exponent :: (@List.nil Int)))) = (exponent_2 :: (@List.nil Int))) ” &&
  “ ((0 : Int) <= exponent_2) ” &&
  “ (exponent_2 <= 47) ” &&
  “ (FactorMachineAtPrime m p original_remainder_2 (Z.quot remainder p) exponent_2 pr_values pe_values) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> ((factor_count + 1)))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count_2 : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 10000001) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 < 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ ((0 : Int) < remainder) ” &&
  “ (remainder <= m) ” &&
  “ (FactorMachineTrialState m (p + 1) remainder pr_values_2 pe_values_2) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count_2 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count_2 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  TT && emp 
|--
  “ (FactorMachineTrialState m (p + 1) remainder (pr_values ++ (p :: (@List.nil Int))) (pe_values ++ (exponent :: (@List.nil Int)))) ” &&
  “ (remainder <= m) ” &&
  “ ((0 : Int) < remainder) ” &&
  “ (((@Zlength Int) ((pe_values ++ (exponent :: (@List.nil Int))))) = (factor_count + 1)) ” &&
  “ (((@Zlength Int) ((pr_values ++ (p :: (@List.nil Int))))) = (factor_count + 1)) ” &&
  “ ((factor_count + 1) < 64) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (FactorMachineTrialState m (p + 1) remainder (pr_values ++ (p :: (@List.nil Int))) (pe_values ++ (exponent :: (@List.nil Int))))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (remainder <= m)

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((0 : Int) < remainder)

noncomputable def solver_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (((@Zlength Int) ((pe_values ++ (exponent :: (@List.nil Int))))) = (factor_count + 1))

noncomputable def solver_entail_wit_4_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (((@Zlength Int) ((pr_values ++ (p :: (@List.nil Int))))) = (factor_count + 1))

noncomputable def solver_entail_wit_4_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  ((factor_count + 1) < 64)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count_2 : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 10000001) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 < 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ ((0 : Int) < remainder) ” &&
  “ (remainder <= m) ” &&
  “ (FactorMachineTrialState m (p + 1) remainder pr_values_2 pe_values_2) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count_2 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count_2 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  TT && emp 
|--
  “ (FactorMachineTrialState m (p + 1) remainder pr_values pe_values) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) ≠ (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (FactorMachineTrialState m (p + 1) remainder pr_values pe_values)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pe" ) ) (0 : Int) (factor_count + 1) (pe_values ++ (1 :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (remainder :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> ((factor_count + 1)))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count_2 : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 <= 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ (ValidFactorTable m pr_values_2 pe_values_2) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count_2 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count_2 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  TT && emp 
|--
  “ (ValidFactorTable m (pr_values ++ (remainder :: (@List.nil Int))) (pe_values ++ (1 :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((pe_values ++ (1 :: (@List.nil Int))))) = (factor_count + 1)) ” &&
  “ (((@Zlength Int) ((pr_values ++ (remainder :: (@List.nil Int))))) = (factor_count + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (ValidFactorTable m (pr_values ++ (remainder :: (@List.nil Int))) (pe_values ++ (1 :: (@List.nil Int))))

noncomputable def solver_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (((@Zlength Int) ((pe_values ++ (1 :: (@List.nil Int))))) = (factor_count + 1))

noncomputable def solver_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (((@Zlength Int) ((pr_values ++ (remainder :: (@List.nil Int))))) = (factor_count + 1))

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder <= 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count_2 : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 <= 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ (ValidFactorTable m pr_values_2 pe_values_2) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count_2 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count_2 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder <= 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  TT && emp 
|--
  “ (ValidFactorTable m pr_values pe_values) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder <= 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (ValidFactorTable m pr_values pe_values)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  EX factor_count_2 : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 <= 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ (ValidFactorTable m pr_values_2 pe_values_2) ” &&
  “ (PrefixChoice pr_values_2 pe_values_2 x (0 : Int) 1 1 1) ” &&
  “ ((0 : Int) <= (WalkSuffix (pr_values_2) (pe_values_2) (x) ((0 : Int)) (1))) ” &&
  “ ((WalkSuffix (pr_values_2) (pe_values_2) (x) ((0 : Int)) (1)) <= m) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count_2 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count_2 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) ,
  TT && emp 
|--
  “ ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m) ” &&
  “ ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) ,
  ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) ,
  ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))

noncomputable def solver_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) ,
  (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))))
|--
  EX factor_count_2 : Int, EX accumulator : Int, EX pr_values_2 : (List Int), EX pe_values_2 : (List Int),
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 <= 64) ” &&
  “ (((@Zlength Int) (pr_values_2)) = factor_count_2) ” &&
  “ (((@Zlength Int) (pe_values_2)) = factor_count_2) ” &&
  “ (ValidFactorTable m pr_values_2 pe_values_2) ” &&
  “ (accumulator = (WalkSuffix (pr_values_2) (pe_values_2) (x) ((0 : Int)) (1))) ” &&
  “ (CycleAnswer m x accumulator) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count_2 pr_values_2)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count_2 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count_2 pe_values_2)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count_2 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> (accumulator))
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  TT && emp 
|--
  “ (CycleAnswer m x (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  (CycleAnswer m x (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))

noncomputable def solver_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))

noncomputable def solver_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  (((0 : Int) + (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (accumulator : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH12 : (CycleAnswer m x accumulator)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> (accumulator))
|--
  EX factor_count_2 : Int, EX base : Int, EX accumulator_2 : Int,
  “ (Spec m x (unsigned_last_nbits ((accumulator + 1)) (64))) ” &&
  “ ((0 : Int) <= factor_count_2) ” &&
  “ (factor_count_2 <= 64) ”
  &&  (uint64Array.seg_shape ( &( "pr" ) ) (0 : Int) factor_count_2)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count_2 64)
  ** (uint64Array.seg_shape ( &( "pe" ) ) (0 : Int) factor_count_2)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count_2 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count_2))
  ** ((( &( "x_" ) )) # UInt64 |-> (base))
  ** ((( &( "total_" ) )) # UInt64 |-> (accumulator_2))
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (accumulator : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH12 : (CycleAnswer m x accumulator)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
|--
  “ (Spec m x (unsigned_last_nbits ((accumulator + 1)) (64))) ”
  &&  (uint64Array.seg_shape ( &( "pr" ) ) (0 : Int) factor_count)
  ** (uint64Array.seg_shape ( &( "pe" ) ) (0 : Int) factor_count)
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (accumulator : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH12 : (CycleAnswer m x accumulator)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
|--
  “ (Spec m x (unsigned_last_nbits ((accumulator + 1)) (64))) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (accumulator : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH12 : (CycleAnswer m x accumulator)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
|--
  (uint64Array.seg_shape ( &( "pr" ) ) (0 : Int) factor_count)
  ** (uint64Array.seg_shape ( &( "pe" ) ) (0 : Int) factor_count)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((Z.rem remainder p) = (0 : Int)) ” &&
  “ ((p * p) <= remainder) ” &&
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000001) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count < 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) < remainder) ” &&
  “ (remainder <= m) ” &&
  “ (FactorMachineTrialState m p remainder pr_values pe_values) ”
  &&  (((( &( "pr" ) ) + (factor_count * sizeof(UINT64)))) # UInt64 |->_)
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : ((p * p) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (p :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((Z.rem remainder p) = (0 : Int)) ” &&
  “ ((p * p) <= remainder) ” &&
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000001) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count < 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) < remainder) ” &&
  “ (remainder <= m) ” &&
  “ (FactorMachineTrialState m p remainder pr_values pe_values) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64 |->_)
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (p :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((Z.rem remainder p) = (0 : Int)) ” &&
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000000) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count < 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= exponent) ” &&
  “ (exponent <= 47) ” &&
  “ (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64 |-> ((Znth (factor_count - factor_count) (exponent :: (@List.nil Int)) (0 : Int))))
  ** (uint64Array.missing_i ( &( "pe" ) ) factor_count factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (original_remainder : Int) (remainder : Int) (exponent : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : ((Z.rem remainder p) = (0 : Int))) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x)) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : ((0 : Int) <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH13 : ((0 : Int) <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values)) ,
  (uint64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ ((Z.rem remainder p) = (0 : Int)) ” &&
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000000) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count < 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= exponent) ” &&
  “ (exponent <= 47) ” &&
  “ (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64 |->_)
  ** (uint64Array.missing_i ( &( "pe" ) ) factor_count factor_count (factor_count + 1) (exponent :: (@List.nil Int)))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1) (p :: (@List.nil Int)))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (remainder > 1) ” &&
  “ ((p * p) > remainder) ” &&
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000001) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count < 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) < remainder) ” &&
  “ (remainder <= m) ” &&
  “ (FactorMachineTrialState m p remainder pr_values pe_values) ”
  &&  (((( &( "pr" ) ) + (factor_count * sizeof(UINT64)))) # UInt64 |->_)
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) (p : Int) ,
forall (PreH1 : (remainder > 1)) (PreH2 : ((p * p) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x)) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : ((0 : Int) <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH14 : ((0 : Int) < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (remainder :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)
|--
  “ (remainder > 1) ” &&
  “ ((p * p) > remainder) ” &&
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ (2 <= p) ” &&
  “ (p <= 10000001) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count < 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) < remainder) ” &&
  “ (remainder <= m) ” &&
  “ (FactorMachineTrialState m p remainder pr_values pe_values) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64 |->_)
  ** (uint64Array.undef_seg ( &( "pe" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) (factor_count + 1) (pr_values ++ (remainder :: (@List.nil Int))))
  ** (uint64Array.undef_seg ( &( "pr" ) ) (factor_count + 1) 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |->_)
  ** ((( &( "total_" ) )) # UInt64 |->_)

noncomputable def solver_partial_solve_wit_7_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (WalkBudget m (0 : Int) (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ (WalkMachineBounds m 1 1 1) ” &&
  “ (WalkGlobalBounds m x) ”
) ∨
(
forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 18446744073709551615)) (PreH2 : (remainder <= 18446744073709551615)) (PreH3 : (x <= 18446744073709551615)) (PreH4 : (m <= 18446744073709551615)) (PreH5 : ((0 : Int) >= (0 : Int))) (PreH6 : (remainder >= (0 : Int))) (PreH7 : (x >= (0 : Int))) (PreH8 : (m >= (0 : Int))) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x)) (PreH16 : ((0 : Int) <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values)) (PreH21 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH22 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (WalkGlobalBounds m x) ” &&
  “ (WalkMachineBounds m 1 1 1) ” &&
  “ (WalkBudget m (0 : Int) (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ”
)

noncomputable def solver_partial_solve_wit_7_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 18446744073709551615)) (PreH2 : (remainder <= 18446744073709551615)) (PreH3 : (x <= 18446744073709551615)) (PreH4 : (m <= 18446744073709551615)) (PreH5 : ((0 : Int) >= (0 : Int))) (PreH6 : (remainder >= (0 : Int))) (PreH7 : (x >= (0 : Int))) (PreH8 : (m >= (0 : Int))) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x)) (PreH16 : ((0 : Int) <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values)) (PreH21 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH22 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (WalkGlobalBounds m x) ”

noncomputable def solver_partial_solve_wit_7_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 18446744073709551615)) (PreH2 : (remainder <= 18446744073709551615)) (PreH3 : (x <= 18446744073709551615)) (PreH4 : (m <= 18446744073709551615)) (PreH5 : ((0 : Int) >= (0 : Int))) (PreH6 : (remainder >= (0 : Int))) (PreH7 : (x >= (0 : Int))) (PreH8 : (m >= (0 : Int))) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x)) (PreH16 : ((0 : Int) <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values)) (PreH21 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH22 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (WalkMachineBounds m 1 1 1) ”

noncomputable def solver_partial_solve_wit_7_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (remainder : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 18446744073709551615)) (PreH2 : (remainder <= 18446744073709551615)) (PreH3 : (x <= 18446744073709551615)) (PreH4 : (m <= 18446744073709551615)) (PreH5 : ((0 : Int) >= (0 : Int))) (PreH6 : (remainder >= (0 : Int))) (PreH7 : (x >= (0 : Int))) (PreH8 : (m >= (0 : Int))) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x)) (PreH16 : ((0 : Int) <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values)) (PreH21 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH22 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  ((( &( "m" ) )) # UInt64 |-> (m))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "t" ) )) # UInt64 |-> (remainder))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (WalkBudget m (0 : Int) (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ”

noncomputable def solver_partial_solve_wit_7_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : Int) (x : Int) (factor_count : Int) (pr_values : (List Int)) (pe_values : (List Int)) ,
forall (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x)) (PreH6 : ((0 : Int) <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Int) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Int) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values)) (PreH11 : (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1)) (PreH12 : ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m)) ,
  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))
|--
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (WalkGlobalBounds m x) ” &&
  “ (WalkMachineBounds m 1 1 1) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1) ” &&
  “ (WalkBudget m (0 : Int) (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ (2 <= m) ” &&
  “ (m <= 100000000000000) ” &&
  “ (1 <= x) ” &&
  “ (x < m) ” &&
  “ (Pre m x) ” &&
  “ ((0 : Int) <= factor_count) ” &&
  “ (factor_count <= 64) ” &&
  “ (((@Zlength Int) (pr_values)) = factor_count) ” &&
  “ (((@Zlength Int) (pe_values)) = factor_count) ” &&
  “ (ValidFactorTable m pr_values pe_values) ” &&
  “ (PrefixChoice pr_values pe_values x (0 : Int) 1 1 1) ” &&
  “ ((0 : Int) <= (WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1))) ” &&
  “ ((WalkSuffix (pr_values) (pe_values) (x) ((0 : Int)) (1)) <= m) ”
  &&  (uint64Array.seg ( &( "pr" ) ) (0 : Int) factor_count pr_values)
  ** (uint64Array.undef_seg ( &( "pr" ) ) factor_count 64)
  ** (uint64Array.seg ( &( "pe" ) ) (0 : Int) factor_count pe_values)
  ** (uint64Array.undef_seg ( &( "pe" ) ) factor_count 64)
  ** ((( &( "nf" ) )) # Int |-> (factor_count))
  ** ((( &( "x_" ) )) # UInt64 |-> (x))
  ** ((( &( "total_" ) )) # UInt64 |-> ((0 : Int)))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_7_pure (programVariables := programVariables) -> solver_partial_solve_wit_7_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_mulmod_safety_wit_1 : mulmod_safety_wit_1 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_2 : mulmod_safety_wit_2 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_3 : mulmod_safety_wit_3 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_4 : mulmod_safety_wit_4 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_5 : mulmod_safety_wit_5 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_6 : mulmod_safety_wit_6 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_7 : mulmod_safety_wit_7 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_8 : mulmod_safety_wit_8 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_9 : mulmod_safety_wit_9 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_10 : mulmod_safety_wit_10 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_11 : mulmod_safety_wit_11 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_12 : mulmod_safety_wit_12 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_13 : mulmod_safety_wit_13 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_14 : mulmod_safety_wit_14 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_15 : mulmod_safety_wit_15 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_16 : mulmod_safety_wit_16 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_17 : mulmod_safety_wit_17 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_18 : mulmod_safety_wit_18 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_19 : mulmod_safety_wit_19 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_20 : mulmod_safety_wit_20 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_21 : mulmod_safety_wit_21 (programVariables := programVariables)
  proof_of_mulmod_safety_wit_22 : mulmod_safety_wit_22 (programVariables := programVariables)
  proof_of_powmod_safety_wit_1 : powmod_safety_wit_1 (programVariables := programVariables)
  proof_of_powmod_safety_wit_2 : powmod_safety_wit_2 (programVariables := programVariables)
  proof_of_powmod_safety_wit_3 : powmod_safety_wit_3 (programVariables := programVariables)
  proof_of_powmod_safety_wit_4 : powmod_safety_wit_4 (programVariables := programVariables)
  proof_of_powmod_safety_wit_5 : powmod_safety_wit_5 (programVariables := programVariables)
  proof_of_powmod_safety_wit_6 : powmod_safety_wit_6 (programVariables := programVariables)
  proof_of_powmod_safety_wit_7 : powmod_safety_wit_7 (programVariables := programVariables)
  proof_of_powmod_safety_wit_8 : powmod_safety_wit_8 (programVariables := programVariables)
  proof_of_powmod_partial_solve_wit_1 : powmod_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_powmod_partial_solve_wit_2 : powmod_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_powmod_partial_solve_wit_3 : powmod_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_gcd__safety_wit_1 : gcd__safety_wit_1 (programVariables := programVariables)
  proof_of_order_safety_wit_1 : order_safety_wit_1 (programVariables := programVariables)
  proof_of_order_safety_wit_2 : order_safety_wit_2 (programVariables := programVariables)
  proof_of_order_safety_wit_3 : order_safety_wit_3 (programVariables := programVariables)
  proof_of_order_safety_wit_4 : order_safety_wit_4 (programVariables := programVariables)
  proof_of_order_safety_wit_5 : order_safety_wit_5 (programVariables := programVariables)
  proof_of_order_safety_wit_6 : order_safety_wit_6 (programVariables := programVariables)
  proof_of_order_safety_wit_7 : order_safety_wit_7 (programVariables := programVariables)
  proof_of_order_safety_wit_8 : order_safety_wit_8 (programVariables := programVariables)
  proof_of_order_safety_wit_9 : order_safety_wit_9 (programVariables := programVariables)
  proof_of_order_safety_wit_10 : order_safety_wit_10 (programVariables := programVariables)
  proof_of_order_safety_wit_11 : order_safety_wit_11 (programVariables := programVariables)
  proof_of_order_safety_wit_12 : order_safety_wit_12 (programVariables := programVariables)
  proof_of_order_safety_wit_13 : order_safety_wit_13 (programVariables := programVariables)
  proof_of_order_safety_wit_14 : order_safety_wit_14 (programVariables := programVariables)
  proof_of_order_safety_wit_15 : order_safety_wit_15 (programVariables := programVariables)
  proof_of_order_safety_wit_16 : order_safety_wit_16 (programVariables := programVariables)
  proof_of_order_safety_wit_17 : order_safety_wit_17 (programVariables := programVariables)
  proof_of_order_safety_wit_18 : order_safety_wit_18 (programVariables := programVariables)
  proof_of_order_safety_wit_19 : order_safety_wit_19 (programVariables := programVariables)
  proof_of_order_safety_wit_20 : order_safety_wit_20 (programVariables := programVariables)
  proof_of_order_safety_wit_21 : order_safety_wit_21 (programVariables := programVariables)
  proof_of_order_safety_wit_22 : order_safety_wit_22 (programVariables := programVariables)
  proof_of_order_partial_solve_wit_1 : order_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_order_partial_solve_wit_2 : order_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_walk_safety_wit_1 : walk_safety_wit_1 (programVariables := programVariables)
  proof_of_walk_safety_wit_2 : walk_safety_wit_2 (programVariables := programVariables)
  proof_of_walk_safety_wit_3 : walk_safety_wit_3 (programVariables := programVariables)
  proof_of_walk_safety_wit_4 : walk_safety_wit_4 (programVariables := programVariables)
  proof_of_walk_safety_wit_5 : walk_safety_wit_5 (programVariables := programVariables)
  proof_of_walk_safety_wit_6 : walk_safety_wit_6 (programVariables := programVariables)
  proof_of_walk_safety_wit_7 : walk_safety_wit_7 (programVariables := programVariables)
  proof_of_walk_safety_wit_8 : walk_safety_wit_8 (programVariables := programVariables)
  proof_of_walk_safety_wit_9 : walk_safety_wit_9 (programVariables := programVariables)
  proof_of_walk_safety_wit_11 : walk_safety_wit_11 (programVariables := programVariables)
  proof_of_walk_safety_wit_12 : walk_safety_wit_12 (programVariables := programVariables)
  proof_of_walk_safety_wit_13 : walk_safety_wit_13 (programVariables := programVariables)
  proof_of_walk_safety_wit_14 : walk_safety_wit_14 (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_1 : walk_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_2 : walk_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_3 : walk_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_4 : walk_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_5 : walk_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_6 : walk_partial_solve_wit_6 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_mulmod_entail_wit_1 : mulmod_entail_wit_1 (programVariables := programVariables)
  proof_of_mulmod_entail_wit_2_1 : mulmod_entail_wit_2_1 (programVariables := programVariables)
  proof_of_mulmod_entail_wit_2_2 : mulmod_entail_wit_2_2 (programVariables := programVariables)
  proof_of_mulmod_entail_wit_2_3 : mulmod_entail_wit_2_3 (programVariables := programVariables)
  proof_of_mulmod_entail_wit_2_4 : mulmod_entail_wit_2_4 (programVariables := programVariables)
  proof_of_mulmod_entail_wit_2_5 : mulmod_entail_wit_2_5 (programVariables := programVariables)
  proof_of_mulmod_entail_wit_2_6 : mulmod_entail_wit_2_6 (programVariables := programVariables)
  proof_of_mulmod_return_wit_1 : mulmod_return_wit_1 (programVariables := programVariables)
  proof_of_powmod_entail_wit_1 : powmod_entail_wit_1 (programVariables := programVariables)
  proof_of_powmod_entail_wit_2_1 : powmod_entail_wit_2_1 (programVariables := programVariables)
  proof_of_powmod_entail_wit_2_2 : powmod_entail_wit_2_2 (programVariables := programVariables)
  proof_of_powmod_return_wit_1 : powmod_return_wit_1 (programVariables := programVariables)
  proof_of_gcd__entail_wit_1 : gcd__entail_wit_1 (programVariables := programVariables)
  proof_of_gcd__entail_wit_2 : gcd__entail_wit_2 (programVariables := programVariables)
  proof_of_gcd__return_wit_1 : gcd__return_wit_1 (programVariables := programVariables)
  proof_of_order_entail_wit_1 : order_entail_wit_1 (programVariables := programVariables)
  proof_of_order_entail_wit_2 : order_entail_wit_2 (programVariables := programVariables)
  proof_of_order_entail_wit_3 : order_entail_wit_3 (programVariables := programVariables)
  proof_of_order_entail_wit_4 : order_entail_wit_4 (programVariables := programVariables)
  proof_of_order_entail_wit_5 : order_entail_wit_5 (programVariables := programVariables)
  proof_of_order_entail_wit_6_1 : order_entail_wit_6_1 (programVariables := programVariables)
  proof_of_order_entail_wit_6_2 : order_entail_wit_6_2 (programVariables := programVariables)
  proof_of_order_entail_wit_6_3 : order_entail_wit_6_3 (programVariables := programVariables)
  proof_of_order_entail_wit_7 : order_entail_wit_7 (programVariables := programVariables)
  proof_of_order_entail_wit_8 : order_entail_wit_8 (programVariables := programVariables)
  proof_of_order_return_wit_1 : order_return_wit_1 (programVariables := programVariables)
  proof_of_order_return_wit_2 : order_return_wit_2 (programVariables := programVariables)
  proof_of_order_return_wit_3 : order_return_wit_3 (programVariables := programVariables)
  proof_of_order_return_wit_4 : order_return_wit_4 (programVariables := programVariables)
  proof_of_order_partial_solve_wit_1_pure : order_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_order_partial_solve_wit_2_pure : order_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_walk_safety_wit_10 : walk_safety_wit_10 (programVariables := programVariables)
  proof_of_walk_entail_wit_1 : walk_entail_wit_1 (programVariables := programVariables)
  proof_of_walk_entail_wit_2 : walk_entail_wit_2 (programVariables := programVariables)
  proof_of_walk_entail_wit_3 : walk_entail_wit_3 (programVariables := programVariables)
  proof_of_walk_entail_wit_4_1 : walk_entail_wit_4_1 (programVariables := programVariables)
  proof_of_walk_entail_wit_4_2 : walk_entail_wit_4_2 (programVariables := programVariables)
  proof_of_walk_entail_wit_5 : walk_entail_wit_5 (programVariables := programVariables)
  proof_of_walk_entail_wit_6 : walk_entail_wit_6 (programVariables := programVariables)
  proof_of_walk_return_wit_1 : walk_return_wit_1 (programVariables := programVariables)
  proof_of_walk_return_wit_2 : walk_return_wit_2 (programVariables := programVariables)
  proof_of_walk_return_wit_3 : walk_return_wit_3 (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_4_pure : walk_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_5_pure : walk_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_walk_partial_solve_wit_6_pure : walk_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7_pure : solver_partial_solve_wit_7_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_goal
