import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P044_837C_two_seals_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def fits_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (1 <= w1)) (PreH2 : (w1 <= 100)) (PreH3 : (1 <= h1)) (PreH4 : (h1 <= 100)) (PreH5 : (1 <= w2)) (PreH6 : (w2 <= 100)) (PreH7 : (1 <= h2)) (PreH8 : (h2 <= 100)) (PreH9 : (1 <= a)) (PreH10 : (a <= 100)) (PreH11 : (1 <= b)) (PreH12 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((w1 + w2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (w1 + w2)) ”

noncomputable def fits_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def fits_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def fits_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h1 > b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((h1 + h2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h1 + h2)) ”

noncomputable def fits_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h2 > b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((h1 + h2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h1 + h2)) ”

noncomputable def fits_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((w1 + w2) > a)) (PreH2 : (1 <= w1)) (PreH3 : (w1 <= 100)) (PreH4 : (1 <= h1)) (PreH5 : (h1 <= 100)) (PreH6 : (1 <= w2)) (PreH7 : (w2 <= 100)) (PreH8 : (1 <= h2)) (PreH9 : (h2 <= 100)) (PreH10 : (1 <= a)) (PreH11 : (a <= 100)) (PreH12 : (1 <= b)) (PreH13 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((h1 + h2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h1 + h2)) ”

noncomputable def fits_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) <= b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ False ”

noncomputable def fits_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) <= b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ False ”

noncomputable def fits_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def fits_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def fits_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def fits_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def fits_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : ((w1 + w2) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def fits_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def fits_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ((( &( "w1" ) )) # Int |-> (w1))
  ** ((( &( "h1" ) )) # Int |-> (h1))
  ** ((( &( "w2" ) )) # Int |-> (w2))
  ** ((( &( "h2" ) )) # Int |-> (h2))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def fits_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
)

noncomputable def fits_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ¬((FitsDims w1 h1 w2 h2 a b))

noncomputable def fits_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
)

noncomputable def fits_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ¬((FitsDims w1 h1 w2 h2 a b))

noncomputable def fits_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : ((w1 + w2) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : ((w1 + w2) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)) ,
  TT && emp 
|--
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
)

noncomputable def fits_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((h1 + h2) > b)) (PreH2 : ((w1 + w2) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)) ,
  ¬((FitsDims w1 h1 w2 h2 a b))

noncomputable def fits_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
)

noncomputable def fits_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ¬((FitsDims w1 h1 w2 h2 a b))

noncomputable def fits_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp
)

noncomputable def fits_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  ¬((FitsDims w1 h1 w2 h2 a b))

noncomputable def fits_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
)

noncomputable def fits_return_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  (FitsDims w1 h1 w2 h2 a b)

noncomputable def fits_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
)

noncomputable def fits_return_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2) <= b)) (PreH4 : ((w1 + w2) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)) ,
  (FitsDims w1 h1 w2 h2 a b)

noncomputable def fits_return_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
)

noncomputable def fits_return_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  (FitsDims w1 h1 w2 h2 a b)

noncomputable def fits_return_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
) ∨
(
forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp
)

noncomputable def fits_return_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w1 : Int) (h1 : Int) (w2 : Int) (h2 : Int) (a : Int) (b : Int) ,
forall (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)) ,
  (FitsDims w1 h1 w2 h2 a b)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth i seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth i seals __default))) <= 100)))) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default))))))) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth i seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth i seals __default))) <= 100)))) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default))))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j (0 : Int) (0 : Int) best)) ,
  ((( &( "ri" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Prod.fst Int Int) (paper)) = a)) (PreH8 : (((@Prod.snd Int Int) (paper)) = b)) (PreH9 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH10 : (((@Zlength Int) (xs_spec)) = n)) (PreH11 : (((@Zlength Int) (ys_spec)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= ri)) (PreH17 : (ri <= 2)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri < 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri <= 2)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  ((( &( "rj" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Prod.fst Int Int) (paper)) = a)) (PreH8 : (((@Prod.snd Int Int) (paper)) = b)) (PreH9 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH10 : (((@Zlength Int) (xs_spec)) = n)) (PreH11 : (((@Zlength Int) (ys_spec)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= ri)) (PreH17 : (ri < 2)) (PreH18 : ((0 : Int) <= rj)) (PreH19 : (rj <= 2)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 20000)) (PreH22 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri = (0 : Int))) (PreH2 : (ri ≠ (0 : Int))) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH5 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH6 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH7 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Prod.fst Int Int) (paper)) = a)) (PreH11 : (((@Prod.snd Int Int) (paper)) = b)) (PreH12 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH13 : (((@Zlength Int) (xs_spec)) = n)) (PreH14 : (((@Zlength Int) (ys_spec)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= ri)) (PreH20 : (ri < 2)) (PreH21 : ((0 : Int) <= rj)) (PreH22 : (rj <= 2)) (PreH23 : ((0 : Int) <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "h1" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
|--
  “ False ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri ≠ (0 : Int))) (PreH2 : (ri = (0 : Int))) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH5 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH6 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH7 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Prod.fst Int Int) (paper)) = a)) (PreH11 : (((@Prod.snd Int Int) (paper)) = b)) (PreH12 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH13 : (((@Zlength Int) (xs_spec)) = n)) (PreH14 : (((@Zlength Int) (ys_spec)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= ri)) (PreH20 : (ri < 2)) (PreH21 : ((0 : Int) <= rj)) (PreH22 : (rj <= 2)) (PreH23 : ((0 : Int) <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "h1" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full y n ys_spec)
|--
  “ False ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (rj ≠ (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (ri ≠ (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "h2" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (rj = (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (ri ≠ (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "h2" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (rj ≠ (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (ri = (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "h2" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (rj = (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (ri = (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "h2" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”
)

noncomputable def solver_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= INT_MAX) ”

noncomputable def solver_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”
)

noncomputable def solver_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= INT_MAX) ”

noncomputable def solver_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”
)

noncomputable def solver_safety_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= INT_MAX) ”

noncomputable def solver_safety_wit_29_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_31_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_31_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”
)

noncomputable def solver_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= INT_MAX) ”

noncomputable def solver_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_33_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_33_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int)))) ”
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int)))) ”
)

noncomputable def solver_safety_wit_34_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_34_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  ((( &( "area" ) )) # Int |->_)
  ** (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int)))) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j (0 : Int) (0 : Int) best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j (0 : Int) (0 : Int) best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri <= 2)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri <= 2)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri < 2)) (PreH19 : ((0 : Int) <= rj)) (PreH20 : (rj <= 2)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ ((ri + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ri + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri < 2)) (PreH19 : ((0 : Int) <= rj)) (PreH20 : (rj <= 2)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((rj + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rj + 1)) ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ri" ) )) # Int |-> (ri))
  ** ((( &( "rj" ) )) # Int |-> (rj))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth i seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth i seals __default))) <= 100)))) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default))))))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 20000) ” &&
  “ (BestBefore paper seals (0 : Int) ((0 : Int) + 1) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth i seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth i seals __default))) <= 100)))) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default))))))) ,
  TT && emp 
|--
  “ (BestBefore paper seals (0 : Int) ((0 : Int) + 1) (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth i seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth i seals __default))) <= 100)))) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default))))))) ,
  (BestBefore paper seals (0 : Int) ((0 : Int) + 1) (0 : Int) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH2 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH3 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH4 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth i seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth i seals __default))) <= 100)))) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default))))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j (0 : Int) (0 : Int) best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j (0 : Int) (0 : Int) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri < 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri <= 2)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (0 : Int) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
|--
  (“ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_2 : Int,
  “ (retval_2 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_entail_wit_5_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
|--
  (EX retval_2 : Int,
  “ (retval_2 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (“ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_5_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_entail_wit_5_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
|--
  (EX retval_2 : Int,
  “ (retval_2 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (“ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_5_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_entail_wit_5_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
|--
  (EX retval_2 : Int,
  “ (retval_2 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 = (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (“ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
|--
  (“ (retval = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_2 : Int,
  “ (retval_2 = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (retval = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
|--
  (EX retval_2 : Int,
  “ (retval_2 = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (“ (retval = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_6_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (retval = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_entail_wit_6_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
|--
  (EX retval_2 : Int,
  “ (retval_2 = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (“ (retval = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_6_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (retval = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_entail_wit_6_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
|--
  (EX retval_2 : Int,
  “ (retval_2 = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_3 : Int,
  “ (retval_3 = 1) ” &&
  “ (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i ys_spec (0 : Int)))))
  ||
  (EX retval_4 : Int,
  “ (retval_4 = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval_4 ≠ (0 : Int)) ”
  &&  (intArray.full x n xs_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.full y n ys_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))
  ||
  (“ (retval = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** ((( &( "h2" ) )) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.full x n xs_spec)
  ** ((( &( "w2" ) )) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** ((( &( "h1" ) )) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** ((( &( "w1" ) )) # Int |-> ((Znth i xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_6_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (retval = 1) ” &&
  “ (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j (0 : Int) (0 : Int) best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals (i + 1) ((i + 1) + 1) (0 : Int) (0 : Int) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j (0 : Int) (0 : Int) best)) ,
  TT && emp 
|--
  “ (BestBefore paper seals (i + 1) ((i + 1) + 1) (0 : Int) (0 : Int) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j (0 : Int) (0 : Int) best)) ,
  (BestBefore paper seals (i + 1) ((i + 1) + 1) (0 : Int) (0 : Int) best)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri <= 2)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i (j + 1) (0 : Int) (0 : Int) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri <= 2)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  TT && emp 
|--
  “ (BestBefore paper seals i (j + 1) (0 : Int) (0 : Int) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri <= 2)) (PreH19 : ((0 : Int) <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri (0 : Int) best)) ,
  (BestBefore paper seals i (j + 1) (0 : Int) (0 : Int) best)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri < 2)) (PreH19 : ((0 : Int) <= rj)) (PreH20 : (rj <= 2)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= (ri + 1)) ” &&
  “ ((ri + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j (ri + 1) (0 : Int) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri < 2)) (PreH19 : ((0 : Int) <= rj)) (PreH20 : (rj <= 2)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best)) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j (ri + 1) (0 : Int) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= ri)) (PreH18 : (ri < 2)) (PreH19 : ((0 : Int) <= rj)) (PreH20 : (rj <= 2)) (PreH21 : ((0 : Int) <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best)) ,
  (BestBefore paper seals i j (ri + 1) (0 : Int) best)

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ” &&
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (rj + 1) (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ” &&
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= 20000) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j ri (rj + 1) (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_10_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= 20000)

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ” &&
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j ri ((0 : Int) + 1) (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ” &&
  “ ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= 20000) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j ri ((0 : Int) + 1) (((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))))

noncomputable def solver_entail_wit_10_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= 20000)

noncomputable def solver_entail_wit_10_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ” &&
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j (0 : Int) (rj + 1) (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int))))) ” &&
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= 20000) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j (0 : Int) (rj + 1) (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))))

noncomputable def solver_entail_wit_10_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= 20000)

noncomputable def solver_entail_wit_10_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ” &&
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j (0 : Int) ((0 : Int) + 1) (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int))))) ” &&
  “ ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= 20000) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j (0 : Int) ((0 : Int) + 1) (((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))))

noncomputable def solver_entail_wit_10_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= 20000)

noncomputable def solver_entail_wit_10_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j ri (rj + 1) best)

noncomputable def solver_entail_wit_10_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j ri ((0 : Int) + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i ys_spec (0 : Int)) * (Znth i xs_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (ri ≠ (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j ri ((0 : Int) + 1) best)

noncomputable def solver_entail_wit_10_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j (0 : Int) (rj + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j ys_spec (0 : Int)) * (Znth j xs_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b)) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (rj ≠ (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j (0 : Int) (rj + 1) best)

noncomputable def solver_entail_wit_10_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j (0 : Int) ((0 : Int) + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((Znth i xs_spec (0 : Int)) * (Znth i ys_spec (0 : Int))) + ((Znth j xs_spec (0 : Int)) * (Znth j ys_spec (0 : Int)))) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b)) (PreH4 : (rj = (0 : Int))) (PreH5 : (rj = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (ri = (0 : Int))) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH10 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH11 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH12 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@Prod.fst Int Int) (paper)) = a)) (PreH16 : (((@Prod.snd Int Int) (paper)) = b)) (PreH17 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH18 : (((@Zlength Int) (xs_spec)) = n)) (PreH19 : (((@Zlength Int) (ys_spec)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : ((0 : Int) <= ri)) (PreH25 : (ri < 2)) (PreH26 : ((0 : Int) <= rj)) (PreH27 : (rj <= 2)) (PreH28 : ((0 : Int) <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best)) (PreH31 : (retval ≠ (0 : Int))) ,
  (BestBefore paper seals i j (0 : Int) ((0 : Int) + 1) best)

noncomputable def solver_entail_wit_10_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (BestBefore paper seals i j ri (rj + 1) best)

noncomputable def solver_entail_wit_10_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j ri ((0 : Int) + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i ys_spec (0 : Int)) (Znth i xs_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri ≠ (0 : Int))) (PreH6 : (ri ≠ (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (BestBefore paper seals i j ri ((0 : Int) + 1) best)

noncomputable def solver_entail_wit_10_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j (0 : Int) (rj + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) a b))) (PreH3 : (rj ≠ (0 : Int))) (PreH4 : (rj ≠ (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (BestBefore paper seals i j (0 : Int) (rj + 1) best)

noncomputable def solver_entail_wit_10_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= (rj + 1)) ” &&
  “ ((rj + 1) <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri (rj + 1) best) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (BestBefore paper seals i j (0 : Int) ((0 : Int) + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((FitsDims (Znth i xs_spec (0 : Int)) (Znth i ys_spec (0 : Int)) (Znth j xs_spec (0 : Int)) (Znth j ys_spec (0 : Int)) a b))) (PreH3 : (rj = (0 : Int))) (PreH4 : (rj = (0 : Int))) (PreH5 : (ri = (0 : Int))) (PreH6 : (ri = (0 : Int))) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH9 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH10 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH11 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Prod.fst Int Int) (paper)) = a)) (PreH15 : (((@Prod.snd Int Int) (paper)) = b)) (PreH16 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH17 : (((@Zlength Int) (xs_spec)) = n)) (PreH18 : (((@Zlength Int) (ys_spec)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : ((0 : Int) <= ri)) (PreH24 : (ri < 2)) (PreH25 : ((0 : Int) <= rj)) (PreH26 : (rj <= 2)) (PreH27 : ((0 : Int) <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best)) (PreH30 : (retval = (0 : Int))) ,
  (BestBefore paper seals i j (0 : Int) ((0 : Int) + 1) best)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (Spec paper seals best) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((Znth i_2 xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 seals __default)))) ∧ ((Znth i_2 ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 seals __default)))))) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2)
) ∨
(
forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best)) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((Znth i_2 xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 seals __default)))) ∧ ((Znth i_2 ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 seals __default)))))) ” &&
  “ (Spec paper seals best) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best)) ,
  forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((Znth i_2 xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 seals __default)))) ∧ ((Znth i_2 ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 seals __default))))))

noncomputable def solver_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH3 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH4 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH5 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Prod.fst Int Int) (paper)) = a)) (PreH9 : (((@Prod.snd Int Int) (paper)) = b)) (PreH10 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH11 : (((@Zlength Int) (xs_spec)) = n)) (PreH12 : (((@Zlength Int) (ys_spec)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1) (0 : Int) (0 : Int) best)) ,
  (Spec paper seals best)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri ≠ (0 : Int))) (PreH2 : (ri ≠ (0 : Int))) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH5 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH6 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH7 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Prod.fst Int Int) (paper)) = a)) (PreH11 : (((@Prod.snd Int Int) (paper)) = b)) (PreH12 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH13 : (((@Zlength Int) (xs_spec)) = n)) (PreH14 : (((@Zlength Int) (ys_spec)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= ri)) (PreH20 : (ri < 2)) (PreH21 : ((0 : Int) <= rj)) (PreH22 : (rj <= 2)) (PreH23 : ((0 : Int) <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((x + (i * sizeof(INT)))) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** (intArray.missing_i x i (0 : Int) n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri = (0 : Int))) (PreH2 : (ri = (0 : Int))) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH5 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH6 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH7 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Prod.fst Int Int) (paper)) = a)) (PreH11 : (((@Prod.snd Int Int) (paper)) = b)) (PreH12 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH13 : (((@Zlength Int) (xs_spec)) = n)) (PreH14 : (((@Zlength Int) (ys_spec)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= ri)) (PreH20 : (ri < 2)) (PreH21 : ((0 : Int) <= rj)) (PreH22 : (rj <= 2)) (PreH23 : ((0 : Int) <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((y + (i * sizeof(INT)))) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** (intArray.missing_i y i (0 : Int) n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri ≠ (0 : Int))) (PreH2 : (rj < 2)) (PreH3 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH4 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH5 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH6 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (((@Prod.fst Int Int) (paper)) = a)) (PreH10 : (((@Prod.snd Int Int) (paper)) = b)) (PreH11 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH12 : (((@Zlength Int) (xs_spec)) = n)) (PreH13 : (((@Zlength Int) (ys_spec)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= ri)) (PreH19 : (ri < 2)) (PreH20 : ((0 : Int) <= rj)) (PreH21 : (rj <= 2)) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 20000)) (PreH24 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((y + (i * sizeof(INT)))) # Int |-> ((Znth i ys_spec (0 : Int))))
  ** (intArray.missing_i y i (0 : Int) n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (ri = (0 : Int))) (PreH2 : (rj < 2)) (PreH3 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH4 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH5 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH6 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (((@Prod.fst Int Int) (paper)) = a)) (PreH10 : (((@Prod.snd Int Int) (paper)) = b)) (PreH11 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH12 : (((@Zlength Int) (xs_spec)) = n)) (PreH13 : (((@Zlength Int) (ys_spec)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= ri)) (PreH19 : (ri < 2)) (PreH20 : ((0 : Int) <= rj)) (PreH21 : (rj <= 2)) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 20000)) (PreH24 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((x + (i * sizeof(INT)))) # Int |-> ((Znth i xs_spec (0 : Int))))
  ** (intArray.missing_i x i (0 : Int) n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (rj ≠ (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (ri ≠ (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((x + (j * sizeof(INT)))) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.missing_i x j (0 : Int) n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (rj = (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (ri ≠ (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((y + (j * sizeof(INT)))) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.missing_i y j (0 : Int) n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (rj ≠ (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (ri = (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((x + (j * sizeof(INT)))) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.missing_i x j (0 : Int) n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (rj = (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (ri = (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((y + (j * sizeof(INT)))) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.missing_i y j (0 : Int) n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (ri ≠ (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH6 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH7 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH8 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@Prod.fst Int Int) (paper)) = a)) (PreH12 : (((@Prod.snd Int Int) (paper)) = b)) (PreH13 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH14 : (((@Zlength Int) (xs_spec)) = n)) (PreH15 : (((@Zlength Int) (ys_spec)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : ((0 : Int) <= ri)) (PreH21 : (ri < 2)) (PreH22 : ((0 : Int) <= rj)) (PreH23 : (rj <= 2)) (PreH24 : ((0 : Int) <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((y + (j * sizeof(INT)))) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.missing_i y j (0 : Int) n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (ri ≠ (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH6 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH7 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH8 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@Prod.fst Int Int) (paper)) = a)) (PreH12 : (((@Prod.snd Int Int) (paper)) = b)) (PreH13 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH14 : (((@Zlength Int) (xs_spec)) = n)) (PreH15 : (((@Zlength Int) (ys_spec)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : ((0 : Int) <= ri)) (PreH21 : (ri < 2)) (PreH22 : ((0 : Int) <= rj)) (PreH23 : (rj <= 2)) (PreH24 : ((0 : Int) <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((x + (j * sizeof(INT)))) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.missing_i x j (0 : Int) n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (ri = (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH6 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH7 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH8 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@Prod.fst Int Int) (paper)) = a)) (PreH12 : (((@Prod.snd Int Int) (paper)) = b)) (PreH13 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH14 : (((@Zlength Int) (xs_spec)) = n)) (PreH15 : (((@Zlength Int) (ys_spec)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : ((0 : Int) <= ri)) (PreH21 : (ri < 2)) (PreH22 : ((0 : Int) <= rj)) (PreH23 : (rj <= 2)) (PreH24 : ((0 : Int) <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((y + (j * sizeof(INT)))) # Int |-> ((Znth j ys_spec (0 : Int))))
  ** (intArray.missing_i y j (0 : Int) n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (ri = (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH6 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH7 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH8 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@Prod.fst Int Int) (paper)) = a)) (PreH12 : (((@Prod.snd Int Int) (paper)) = b)) (PreH13 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH14 : (((@Zlength Int) (xs_spec)) = n)) (PreH15 : (((@Zlength Int) (ys_spec)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : ((0 : Int) <= ri)) (PreH21 : (ri < 2)) (PreH22 : ((0 : Int) <= rj)) (PreH23 : (rj <= 2)) (PreH24 : ((0 : Int) <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (((x + (j * sizeof(INT)))) # Int |-> ((Znth j xs_spec (0 : Int))))
  ** (intArray.missing_i x j (0 : Int) n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (rj ≠ (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (ri ≠ (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (1 <= (Znth i ys_spec (0 : Int))) ” &&
  “ ((Znth i ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth i xs_spec (0 : Int))) ” &&
  “ ((Znth i xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j ys_spec (0 : Int))) ” &&
  “ ((Znth j ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j xs_spec (0 : Int))) ” &&
  “ ((Znth j xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= a) ” &&
  “ (a <= 100) ” &&
  “ (1 <= b) ” &&
  “ (b <= 100) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (rj = (0 : Int))) (PreH3 : (ri ≠ (0 : Int))) (PreH4 : (ri ≠ (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (1 <= (Znth i ys_spec (0 : Int))) ” &&
  “ ((Znth i ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth i xs_spec (0 : Int))) ” &&
  “ ((Znth i xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j xs_spec (0 : Int))) ” &&
  “ ((Znth j xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j ys_spec (0 : Int))) ” &&
  “ ((Znth j ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= a) ” &&
  “ (a <= 100) ” &&
  “ (1 <= b) ” &&
  “ (b <= 100) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (ri ≠ (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj ≠ (0 : Int))) (PreH2 : (rj ≠ (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (ri = (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)
|--
  “ (1 <= (Znth i xs_spec (0 : Int))) ” &&
  “ ((Znth i xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth i ys_spec (0 : Int))) ” &&
  “ ((Znth i ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j ys_spec (0 : Int))) ” &&
  “ ((Znth j ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j xs_spec (0 : Int))) ” &&
  “ ((Znth j xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= a) ” &&
  “ (a <= 100) ” &&
  “ (1 <= b) ” &&
  “ (b <= 100) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (rj ≠ (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (paper : (Int × Int)) (seals : (List (Int × Int))) (x : Int) (y : Int) (n : Int) (a : Int) (b : Int) (xs_spec : (List Int)) (ys_spec : (List Int)) (i : Int) (j : Int) (ri : Int) (rj : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (rj = (0 : Int))) (PreH2 : (rj = (0 : Int))) (PreH3 : (ri = (0 : Int))) (PreH4 : (ri = (0 : Int))) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@Prod.fst Int Int) (paper)))) (PreH7 : (((@Prod.fst Int Int) (paper)) <= 100)) (PreH8 : (1 <= ((@Prod.snd Int Int) (paper)))) (PreH9 : (((@Prod.snd Int Int) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@Prod.fst Int Int) (paper)) = a)) (PreH13 : (((@Prod.snd Int Int) (paper)) = b)) (PreH14 : (n = ((@Zlength (Int × Int)) (seals)))) (PreH15 : (((@Zlength Int) (xs_spec)) = n)) (PreH16 : (((@Zlength Int) (ys_spec)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default))))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= ri)) (PreH22 : (ri < 2)) (PreH23 : ((0 : Int) <= rj)) (PreH24 : (rj <= 2)) (PreH25 : ((0 : Int) <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best)) ,
  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)
|--
  “ (1 <= (Znth i xs_spec (0 : Int))) ” &&
  “ ((Znth i xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth i ys_spec (0 : Int))) ” &&
  “ ((Znth i ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j xs_spec (0 : Int))) ” &&
  “ ((Znth j xs_spec (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth j ys_spec (0 : Int))) ” &&
  “ ((Znth j ys_spec (0 : Int)) <= 100) ” &&
  “ (1 <= a) ” &&
  “ (a <= 100) ” &&
  “ (1 <= b) ” &&
  “ (b <= 100) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (rj = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (ri = (0 : Int)) ” &&
  “ (rj < 2) ” &&
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) ((Znth k seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth k seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth k seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth k seals __default))) <= 100)) ∧ ((Znth k xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth k seals __default))))) ∧ ((Znth k ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth k seals __default)))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= ri) ” &&
  “ (ri < 2) ” &&
  “ ((0 : Int) <= rj) ” &&
  “ (rj <= 2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 20000) ” &&
  “ (BestBefore paper seals i j ri rj best) ”
  &&  (intArray.full y n ys_spec)
  ** (intArray.full x n xs_spec)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_fits_safety_wit_1 : fits_safety_wit_1 (programVariables := programVariables)
  proof_of_fits_safety_wit_2 : fits_safety_wit_2 (programVariables := programVariables)
  proof_of_fits_safety_wit_3 : fits_safety_wit_3 (programVariables := programVariables)
  proof_of_fits_safety_wit_4 : fits_safety_wit_4 (programVariables := programVariables)
  proof_of_fits_safety_wit_5 : fits_safety_wit_5 (programVariables := programVariables)
  proof_of_fits_safety_wit_6 : fits_safety_wit_6 (programVariables := programVariables)
  proof_of_fits_safety_wit_7 : fits_safety_wit_7 (programVariables := programVariables)
  proof_of_fits_safety_wit_8 : fits_safety_wit_8 (programVariables := programVariables)
  proof_of_fits_safety_wit_9 : fits_safety_wit_9 (programVariables := programVariables)
  proof_of_fits_safety_wit_10 : fits_safety_wit_10 (programVariables := programVariables)
  proof_of_fits_safety_wit_11 : fits_safety_wit_11 (programVariables := programVariables)
  proof_of_fits_safety_wit_12 : fits_safety_wit_12 (programVariables := programVariables)
  proof_of_fits_safety_wit_13 : fits_safety_wit_13 (programVariables := programVariables)
  proof_of_fits_safety_wit_14 : fits_safety_wit_14 (programVariables := programVariables)
  proof_of_fits_safety_wit_15 : fits_safety_wit_15 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
  proof_of_solver_safety_wit_60 : solver_safety_wit_60 (programVariables := programVariables)
  proof_of_solver_safety_wit_61 : solver_safety_wit_61 (programVariables := programVariables)
  proof_of_solver_safety_wit_62 : solver_safety_wit_62 (programVariables := programVariables)
  proof_of_solver_safety_wit_63 : solver_safety_wit_63 (programVariables := programVariables)
  proof_of_solver_safety_wit_64 : solver_safety_wit_64 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_4 : solver_entail_wit_5_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_5 : solver_entail_wit_5_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_6 : solver_entail_wit_5_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_7 : solver_entail_wit_5_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_8 : solver_entail_wit_5_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_3 : solver_entail_wit_6_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_4 : solver_entail_wit_6_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_5 : solver_entail_wit_6_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_6 : solver_entail_wit_6_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_7 : solver_entail_wit_6_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_8 : solver_entail_wit_6_8 (programVariables := programVariables)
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
  proof_of_fits_return_wit_1 : fits_return_wit_1 (programVariables := programVariables)
  proof_of_fits_return_wit_2 : fits_return_wit_2 (programVariables := programVariables)
  proof_of_fits_return_wit_3 : fits_return_wit_3 (programVariables := programVariables)
  proof_of_fits_return_wit_4 : fits_return_wit_4 (programVariables := programVariables)
  proof_of_fits_return_wit_5 : fits_return_wit_5 (programVariables := programVariables)
  proof_of_fits_return_wit_6 : fits_return_wit_6 (programVariables := programVariables)
  proof_of_fits_return_wit_7 : fits_return_wit_7 (programVariables := programVariables)
  proof_of_fits_return_wit_8 : fits_return_wit_8 (programVariables := programVariables)
  proof_of_fits_return_wit_9 : fits_return_wit_9 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_5 : solver_entail_wit_10_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_6 : solver_entail_wit_10_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_7 : solver_entail_wit_10_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_8 : solver_entail_wit_10_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_9 : solver_entail_wit_10_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_10 : solver_entail_wit_10_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_11 : solver_entail_wit_10_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_12 : solver_entail_wit_10_12 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_goal
