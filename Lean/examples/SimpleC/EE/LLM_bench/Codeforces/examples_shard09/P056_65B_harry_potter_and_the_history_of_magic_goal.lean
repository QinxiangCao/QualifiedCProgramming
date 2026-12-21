import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P056_65B_harry_potter_and_the_history_of_magic_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def next_year_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ ((y ≠ (INT_MIN)) ∨ (1000 ≠ (-1))) ” &&
  “ (1000 ≠ (0 : Int)) ”

noncomputable def next_year_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (((Z.quot y 100) ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def next_year_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ ((y ≠ (INT_MIN)) ∨ (100 ≠ (-1))) ” &&
  “ (100 ≠ (0 : Int)) ”

noncomputable def next_year_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (((Z.quot y 10) ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def next_year_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ ((y ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def next_year_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ ((y ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def next_year_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def next_year_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def next_year_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def next_year_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def next_year_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def next_year_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (1000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000) ”

noncomputable def next_year_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "best" ) )) # Int |->_)
  ** (intArray.full ( &( "d" ) ) 4 ((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def next_year_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "best" ) )) # Int |->_)
  ** (intArray.full ( &( "d" ) ) 4 ((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((-1)))
  ** (intArray.full ( &( "d" ) ) 4 ((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def next_year_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos <= 4)) (PreH7 : ((-1) <= best)) (PreH8 : (best <= 2011)) (PreH9 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH10 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH11 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH12 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH13 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH14 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH15 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH16 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH17 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def next_year_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos < 4)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= 4)) (PreH8 : ((-1) <= best)) (PreH9 : (best <= 2011)) (PreH10 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH11 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH12 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH13 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH14 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH15 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH16 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH18 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
  ** ((( &( "old" ) )) # Int |-> ((Znth pos (YearDigits (y)) (0 : Int))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def next_year_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos = (0 : Int))) (PreH2 : (pos < 4)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos <= 4)) (PreH9 : ((-1) <= best)) (PreH10 : (best <= 2011)) (PreH11 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH12 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH13 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH14 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH15 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH16 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH17 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH19 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
  ** ((( &( "old" ) )) # Int |-> ((Znth pos (YearDigits (y)) (0 : Int))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ (0 : Int))) (PreH2 : (pos < 4)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos <= 4)) (PreH9 : ((-1) <= best)) (PreH10 : (best <= 2011)) (PreH11 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH12 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH13 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH14 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH15 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH16 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH17 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH19 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
  ** ((( &( "old" ) )) # Int |-> ((Znth pos (YearDigits (y)) (0 : Int))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def next_year_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < 4)) (PreH7 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH8 : ((DigitLower (pos)) <= v)) (PreH9 : (v <= 10)) (PreH10 : ((-1) <= best)) (PreH11 : (best <= 2011)) (PreH12 : (BestScanned y prev pos v best)) (PreH13 : (v = (DigitLower (pos)))) (PreH14 : (digits = (YearDigits (y)))) (PreH15 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH16 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH18 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH20 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH22 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full ( &( "d" ) ) 4 digits)
|--
  “ (9 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 9) ”

noncomputable def next_year_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < 4)) (PreH7 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH8 : ((DigitLower (pos)) <= v)) (PreH9 : (v <= 10)) (PreH10 : ((-1) <= best)) (PreH11 : (best <= 2011)) (PreH12 : (BestScanned y prev pos v best)) (PreH13 : ((DigitLower (pos)) < v)) (PreH14 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH15 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH16 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH18 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH20 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH22 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full ( &( "d" ) ) 4 digits)
|--
  “ (9 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 9) ”

noncomputable def next_year_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
)

noncomputable def next_year_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ”

noncomputable def next_year_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”

noncomputable def next_year_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
)

noncomputable def next_year_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ”

noncomputable def next_year_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”

noncomputable def next_year_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
)

noncomputable def next_year_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ”

noncomputable def next_year_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”

noncomputable def next_year_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
)

noncomputable def next_year_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ”

noncomputable def next_year_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”

noncomputable def next_year_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
)

noncomputable def next_year_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ”

noncomputable def next_year_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”

noncomputable def next_year_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
)

noncomputable def next_year_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ”

noncomputable def next_year_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”

noncomputable def next_year_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((( &( "cand" ) )) # Int |->_)
  ** (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def next_year_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000) ”

noncomputable def next_year_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def next_year_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def next_year_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def next_year_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def next_year_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
)

noncomputable def next_year_safety_wit_35_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ”

noncomputable def next_year_safety_wit_35_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”

noncomputable def next_year_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
)

noncomputable def next_year_safety_wit_36_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ”

noncomputable def next_year_safety_wit_36_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”

noncomputable def next_year_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
)

noncomputable def next_year_safety_wit_37_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ”

noncomputable def next_year_safety_wit_37_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”

noncomputable def next_year_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
)

noncomputable def next_year_safety_wit_38_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ”

noncomputable def next_year_safety_wit_38_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”

noncomputable def next_year_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
)

noncomputable def next_year_safety_wit_39_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ”

noncomputable def next_year_safety_wit_39_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”

noncomputable def next_year_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
)

noncomputable def next_year_safety_wit_40_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ”

noncomputable def next_year_safety_wit_40_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”

noncomputable def next_year_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((( &( "cand" ) )) # Int |->_)
  ** (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def next_year_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000) ”

noncomputable def next_year_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def next_year_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def next_year_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def next_year_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def next_year_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000) ”

noncomputable def next_year_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000) ”

noncomputable def next_year_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (2011 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2011) ”

noncomputable def next_year_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (2011 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2011) ”

noncomputable def next_year_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def next_year_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def next_year_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def next_year_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def next_year_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def next_year_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def next_year_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  (intArray.full ( &( "d" ) ) 4 ((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))))
|--
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 2011) ” &&
  “ (BestScanned y prev (0 : Int) (DigitLower ((0 : Int))) (-1)) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
) ∨
(
forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  TT && emp 
|--
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ (BestScanned y prev (0 : Int) (DigitLower ((0 : Int))) (-1)) ” &&
  “ (((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))) = (YearDigits (y))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  (BestScanned y prev (0 : Int) (DigitLower ((0 : Int))) (-1))

noncomputable def next_year_entail_wit_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  (((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))) = (YearDigits (y)))

noncomputable def next_year_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos = (0 : Int))) (PreH2 : (pos < 4)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos <= 4)) (PreH9 : ((-1) <= best)) (PreH10 : (best <= 2011)) (PreH11 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH12 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH13 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH14 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH15 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH16 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH17 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH19 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
|--
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= 1) ” &&
  “ (1 <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos 1 best) ” &&
  “ (1 = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits))
  ||
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= 1) ” &&
  “ (1 <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos 1 best) ” &&
  “ ((DigitLower (pos)) < 1) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((1 - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits))

noncomputable def next_year_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ (0 : Int))) (PreH2 : (pos < 4)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos <= 4)) (PreH9 : ((-1) <= best)) (PreH10 : (best <= 2011)) (PreH11 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH12 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH13 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH14 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH15 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH16 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH17 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH19 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
|--
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (0 : Int) best) ” &&
  “ ((0 : Int) = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits))
  ||
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (0 : Int) best) ” &&
  “ ((DigitLower (pos)) < (0 : Int)) ” &&
  “ (digits = ((@replace_Znth Int) (pos) (((0 : Int) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits))

noncomputable def next_year_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))

noncomputable def next_year_entail_wit_3_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)))

noncomputable def next_year_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))

noncomputable def next_year_entail_wit_3_2_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))))

noncomputable def next_year_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_3_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_3_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))

noncomputable def next_year_entail_wit_3_3_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))))

noncomputable def next_year_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_4_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_4_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_4_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))

noncomputable def next_year_entail_wit_3_4_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)))

noncomputable def next_year_entail_wit_3_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_5_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_5_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_5_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_5_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_5_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_5_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))))

noncomputable def next_year_entail_wit_3_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_6_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_6_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_6_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_6_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_6_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_6_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)))

noncomputable def next_year_entail_wit_3_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_7_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_7_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_7_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_7_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_7_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))))

noncomputable def next_year_entail_wit_3_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_8_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_8_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_8_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_8_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_8_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_8_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)))

noncomputable def next_year_entail_wit_3_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_9_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_9_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_9_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_9_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_9_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_9_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_9_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)))

noncomputable def next_year_entail_wit_3_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_10_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_10_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_10_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_10_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_10_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_10_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_10_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))))

noncomputable def next_year_entail_wit_3_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_11_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_11_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_11_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_11_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_11_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_11_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)))

noncomputable def next_year_entail_wit_3_11_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_11_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)))

noncomputable def next_year_entail_wit_3_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_3_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_12_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_12_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_12_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_12_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_12_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_3_12_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)))

noncomputable def next_year_entail_wit_3_12_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev pos (v + 1) best)

noncomputable def next_year_entail_wit_3_12_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))))

noncomputable def next_year_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
|--
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= 4) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ (((@replace_Znth Int) (pos) (old) (digits)) = digits) ”
  &&  emp
)

noncomputable def next_year_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best)

noncomputable def next_year_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (old) (digits)) = digits)

noncomputable def next_year_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
|--
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= 4) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ”
  &&  (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ (((@replace_Znth Int) (pos) (old) (digits)) = (YearDigits (y))) ”
  &&  emp
)

noncomputable def next_year_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_4_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_4_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_4_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)

noncomputable def next_year_entail_wit_4_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))

noncomputable def next_year_entail_wit_4_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best)

noncomputable def next_year_entail_wit_4_2_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (((@replace_Znth Int) (pos) (old) (digits)) = (YearDigits (y)))

noncomputable def next_year_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos >= 4)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= 4)) (PreH8 : ((-1) <= best)) (PreH9 : (best <= 2011)) (PreH10 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH11 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH12 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH13 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH14 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH15 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH16 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH18 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ (NextYearResult y prev best) ”
  &&  emp
) ∨
(
forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos >= 4)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= 4)) (PreH8 : ((-1) <= best)) (PreH9 : (best <= 2011)) (PreH10 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH11 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH12 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH13 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH14 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH15 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH16 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH18 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ (NextYearResult y prev best) ”
  &&  emp
)

noncomputable def next_year_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos >= 4)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= 4)) (PreH8 : ((-1) <= best)) (PreH9 : (best <= 2011)) (PreH10 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH11 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH12 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH13 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH14 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH15 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH16 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH18 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  (NextYearResult y prev best)

noncomputable def next_year_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos < 4)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= 4)) (PreH8 : ((-1) <= best)) (PreH9 : (best <= 2011)) (PreH10 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH11 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH12 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH13 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH14 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH15 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH16 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH18 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 (YearDigits (y)))
|--
  “ (pos < 4) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= 4) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (DigitLower (pos)) best) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (pos * sizeof(INT)))) # Int |-> ((Znth pos (YearDigits (y)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) pos (0 : Int) 4 (YearDigits (y)))

noncomputable def next_year_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 digits)
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ (v = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "d" ) ) pos (0 : Int) 4 digits)

noncomputable def next_year_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 digits)
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ ((DigitLower (pos)) < v) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "d" ) ) pos (0 : Int) 4 digits)

noncomputable def next_year_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ (v = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) (0 : Int) (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ (v = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (1 * sizeof(INT)))) # Int |-> ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) 1 (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ (v = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (2 * sizeof(INT)))) # Int |-> ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) 2 (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ (v = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (3 * sizeof(INT)))) # Int |-> ((Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) 3 (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ ((DigitLower (pos)) < v) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) (0 : Int) (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ ((DigitLower (pos)) < v) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (1 * sizeof(INT)))) # Int |-> ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) 1 (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ ((DigitLower (pos)) < v) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (2 * sizeof(INT)))) # Int |-> ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) 2 (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  “ (v <= 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ ((DigitLower (pos)) < v) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (3 * sizeof(INT)))) # Int |-> ((Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))))
  ** (intArray.missing_i ( &( "d" ) ) 3 (0 : Int) 4 ((@replace_Znth Int) (pos) (v) (digits)))

noncomputable def next_year_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 digits)
|--
  “ (v > 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ (v = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "d" ) ) pos (0 : Int) 4 digits)

noncomputable def next_year_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (intArray.full ( &( "d" ) ) 4 digits)
|--
  “ (v > 9) ” &&
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= v) ” &&
  “ (v <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos v best) ” &&
  “ ((DigitLower (pos)) < v) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (((( &( "d" ) ) + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "d" ) ) pos (0 : Int) 4 digits)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full years n input_years)
  ** (intArray.full_shape out n)
|--
  “ (1000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "prev" ) )) # Int |-> (1000))
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full years n input_years)
  ** (intArray.full_shape out n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (intArray.missing_i_shape out i i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (intArray.missing_i_shape out i i n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int))))
  ** (intArray.missing_i_shape out i i n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int))))
  ** (intArray.missing_i_shape out i i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (intArray.full years n input_years)
  ** (intArray.seg out (0 : Int) i done)
  ** (intArray.seg_shape out i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (intArray.full years n input_years)
  ** (intArray.full_shape out n)
|--
  EX done : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = ((@Zlength Int) (done))) ” &&
  “ (1000 = (PreviousYear (done))) ” &&
  “ (GreedyPrefix input_years done) ”
  &&  (intArray.full years n input_years)
  ** (intArray.seg out (0 : Int) (0 : Int) done)
  ** (intArray.seg_shape out (0 : Int) n)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (intArray.full_shape out n)
|--
  “ (GreedyPrefix input_years (@List.nil Int)) ” &&
  “ (1000 = (PreviousYear ((@List.nil Int)))) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  (intArray.seg_shape out (0 : Int) n)
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (intArray.full_shape out n)
|--
  “ (GreedyPrefix input_years (@List.nil Int)) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (intArray.full_shape out n)
|--
  “ (1000 = (PreviousYear ((@List.nil Int)))) ”

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (intArray.full_shape out n)
|--
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (intArray.full_shape out n)
|--
  (intArray.seg_shape out (0 : Int) n)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (intArray.full years n input_years)
  ** (intArray.seg out (0 : Int) i done)
  ** (intArray.seg_shape out i n)
|--
  EX done_2 : (List Int), EX old_out : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i = ((@Zlength Int) (done_2))) ” &&
  “ (prev = (PreviousYear (done_2))) ” &&
  “ (GreedyPrefix input_years done_2) ”
  &&  (intArray.full years n input_years)
  ** (intArray.seg out (0 : Int) i done_2)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (intArray.missing_i_shape out i i n)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (intArray.seg_shape out (i + 1) n)
|--
  (intArray.missing_i_shape out i i n)
)

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (intArray.seg_shape out (i + 1) n)
|--
  (intArray.missing_i_shape out i i n)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)
|--
  EX done_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((i + 1) = ((@Zlength Int) (done_2))) ” &&
  “ ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) = (PreviousYear (done_2))) ” &&
  “ (GreedyPrefix input_years done_2) ”
  &&  (intArray.full years n input_years)
  ** (intArray.seg out (0 : Int) (i + 1) done_2)
  ** (intArray.seg_shape out (i + 1) n)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.missing_i_shape out i i n)
|--
  EX done_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((i + 1) = ((@Zlength Int) (done_2))) ” &&
  “ ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) = (PreviousYear (done_2))) ” &&
  “ (GreedyPrefix input_years done_2) ”
  &&  (intArray.seg out (0 : Int) (i + 1) done_2)
  ** (intArray.seg_shape out (i + 1) n)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (intArray.full years n input_years)
  ** (intArray.seg out (0 : Int) i done)
  ** (intArray.seg_shape out i n)
|--
  EX result : (List Int),
  “ (1 = 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years ((@Option.some (List Int)) (result))) ”
  &&  (intArray.full out n result)
  ** (intArray.full years n input_years)
) ∨
(
forall (input_years : (List Int)) (n : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years ((@Option.some (List Int)) (done))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years ((@Option.some (List Int)) (done)))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years (@Option.none (List Int))) ”
  &&  (intArray.full_shape out n)
  ** (intArray.full years n input_years)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.missing_i_shape out i i n)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years (@Option.none (List Int))) ”
  &&  (intArray.full_shape out n)
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.missing_i_shape out i i n)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years (@Option.none (List Int))) ”

noncomputable def solver_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.missing_i_shape out i i n)
|--
  (intArray.full_shape out n)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (input_years)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (i = ((@Zlength Int) (done)))) (PreH8 : (prev = (PreviousYear (done)))) (PreH9 : (GreedyPrefix input_years done)) ,
  (intArray.full years n input_years)
  ** (intArray.seg out (0 : Int) i done)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (intArray.missing_i_shape out i i n)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i = ((@Zlength Int) (done))) ” &&
  “ (prev = (PreviousYear (done))) ” &&
  “ (GreedyPrefix input_years done) ”
  &&  (((years + (i * sizeof(INT)))) # Int |-> ((Znth i input_years (0 : Int))))
  ** (intArray.missing_i years i (0 : Int) n input_years)
  ** (intArray.seg out (0 : Int) i done)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (intArray.missing_i_shape out i i n)

noncomputable def solver_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (input_years)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (i = ((@Zlength Int) (done)))) (PreH8 : (prev = (PreviousYear (done)))) (PreH9 : (GreedyPrefix input_years done)) ,
  (intArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (intArray.missing_i_shape out i i n)
|--
  “ (prev <= 2011) ” &&
  “ (1000 <= prev) ”
) ∨
(
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (prev <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (prev >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (n = ((@Zlength Int) (input_years)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i = ((@Zlength Int) (done)))) (PreH14 : (prev = (PreviousYear (done)))) (PreH15 : (GreedyPrefix input_years done)) ,
  (intArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (intArray.missing_i_shape out i i n)
|--
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ”
)

noncomputable def solver_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (prev <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (prev >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (n = ((@Zlength Int) (input_years)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i = ((@Zlength Int) (done)))) (PreH14 : (prev = (PreviousYear (done)))) (PreH15 : (GreedyPrefix input_years done)) ,
  (intArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (intArray.missing_i_shape out i i n)
|--
  “ (1000 <= prev) ”

noncomputable def solver_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (prev <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (prev >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (n = ((@Zlength Int) (input_years)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i = ((@Zlength Int) (done)))) (PreH14 : (prev = (PreviousYear (done)))) (PreH15 : (GreedyPrefix input_years done)) ,
  (intArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (intArray.missing_i_shape out i i n)
|--
  “ (prev <= 2011) ”

noncomputable def solver_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (input_years)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (i = ((@Zlength Int) (done)))) (PreH8 : (prev = (PreviousYear (done)))) (PreH9 : (GreedyPrefix input_years done)) ,
  (intArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)
|--
  “ (1000 <= (Znth i input_years (0 : Int))) ” &&
  “ ((Znth i input_years (0 : Int)) <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i = ((@Zlength Int) (done))) ” &&
  “ (prev = (PreviousYear (done))) ” &&
  “ (GreedyPrefix input_years done) ”
  &&  (intArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_2_pure (programVariables := programVariables) -> solver_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (intArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)
|--
  “ (NextYearResult (Znth i input_years (0 : Int)) prev retval) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i = ((@Zlength Int) (done))) ” &&
  “ (prev = (PreviousYear (done))) ” &&
  “ (GreedyPrefix input_years done) ”
  &&  (((out + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i out i (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)
|--
  “ (NextYearResult (Znth i input_years (0 : Int)) prev retval) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i = ((@Zlength Int) (done))) ” &&
  “ (prev = (PreviousYear (done))) ” &&
  “ (GreedyPrefix input_years done) ”
  &&  (((out + (i * sizeof(INT)))) # Int |-> ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int))))
  ** (intArray.missing_i out i (0 : Int) (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)
|--
  “ ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int)) ” &&
  “ (NextYearResult (Znth i input_years (0 : Int)) prev retval) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i = ((@Zlength Int) (done))) ” &&
  “ (prev = (PreviousYear (done))) ” &&
  “ (GreedyPrefix input_years done) ”
  &&  (((out + (i * sizeof(INT)))) # Int |-> ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int))))
  ** (intArray.missing_i out i (0 : Int) (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (intArray.full years n input_years)
  ** (intArray.missing_i_shape out i i n)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_next_year_safety_wit_1 : next_year_safety_wit_1 (programVariables := programVariables)
  proof_of_next_year_safety_wit_2 : next_year_safety_wit_2 (programVariables := programVariables)
  proof_of_next_year_safety_wit_3 : next_year_safety_wit_3 (programVariables := programVariables)
  proof_of_next_year_safety_wit_4 : next_year_safety_wit_4 (programVariables := programVariables)
  proof_of_next_year_safety_wit_5 : next_year_safety_wit_5 (programVariables := programVariables)
  proof_of_next_year_safety_wit_6 : next_year_safety_wit_6 (programVariables := programVariables)
  proof_of_next_year_safety_wit_7 : next_year_safety_wit_7 (programVariables := programVariables)
  proof_of_next_year_safety_wit_8 : next_year_safety_wit_8 (programVariables := programVariables)
  proof_of_next_year_safety_wit_9 : next_year_safety_wit_9 (programVariables := programVariables)
  proof_of_next_year_safety_wit_10 : next_year_safety_wit_10 (programVariables := programVariables)
  proof_of_next_year_safety_wit_11 : next_year_safety_wit_11 (programVariables := programVariables)
  proof_of_next_year_safety_wit_12 : next_year_safety_wit_12 (programVariables := programVariables)
  proof_of_next_year_safety_wit_13 : next_year_safety_wit_13 (programVariables := programVariables)
  proof_of_next_year_safety_wit_14 : next_year_safety_wit_14 (programVariables := programVariables)
  proof_of_next_year_safety_wit_15 : next_year_safety_wit_15 (programVariables := programVariables)
  proof_of_next_year_safety_wit_16 : next_year_safety_wit_16 (programVariables := programVariables)
  proof_of_next_year_safety_wit_17 : next_year_safety_wit_17 (programVariables := programVariables)
  proof_of_next_year_safety_wit_18 : next_year_safety_wit_18 (programVariables := programVariables)
  proof_of_next_year_safety_wit_19 : next_year_safety_wit_19 (programVariables := programVariables)
  proof_of_next_year_safety_wit_20 : next_year_safety_wit_20 (programVariables := programVariables)
  proof_of_next_year_safety_wit_21 : next_year_safety_wit_21 (programVariables := programVariables)
  proof_of_next_year_safety_wit_28 : next_year_safety_wit_28 (programVariables := programVariables)
  proof_of_next_year_safety_wit_29 : next_year_safety_wit_29 (programVariables := programVariables)
  proof_of_next_year_safety_wit_30 : next_year_safety_wit_30 (programVariables := programVariables)
  proof_of_next_year_safety_wit_31 : next_year_safety_wit_31 (programVariables := programVariables)
  proof_of_next_year_safety_wit_32 : next_year_safety_wit_32 (programVariables := programVariables)
  proof_of_next_year_safety_wit_33 : next_year_safety_wit_33 (programVariables := programVariables)
  proof_of_next_year_safety_wit_34 : next_year_safety_wit_34 (programVariables := programVariables)
  proof_of_next_year_safety_wit_41 : next_year_safety_wit_41 (programVariables := programVariables)
  proof_of_next_year_safety_wit_42 : next_year_safety_wit_42 (programVariables := programVariables)
  proof_of_next_year_safety_wit_43 : next_year_safety_wit_43 (programVariables := programVariables)
  proof_of_next_year_safety_wit_44 : next_year_safety_wit_44 (programVariables := programVariables)
  proof_of_next_year_safety_wit_45 : next_year_safety_wit_45 (programVariables := programVariables)
  proof_of_next_year_safety_wit_46 : next_year_safety_wit_46 (programVariables := programVariables)
  proof_of_next_year_safety_wit_47 : next_year_safety_wit_47 (programVariables := programVariables)
  proof_of_next_year_safety_wit_48 : next_year_safety_wit_48 (programVariables := programVariables)
  proof_of_next_year_safety_wit_49 : next_year_safety_wit_49 (programVariables := programVariables)
  proof_of_next_year_safety_wit_50 : next_year_safety_wit_50 (programVariables := programVariables)
  proof_of_next_year_safety_wit_51 : next_year_safety_wit_51 (programVariables := programVariables)
  proof_of_next_year_safety_wit_52 : next_year_safety_wit_52 (programVariables := programVariables)
  proof_of_next_year_safety_wit_53 : next_year_safety_wit_53 (programVariables := programVariables)
  proof_of_next_year_safety_wit_54 : next_year_safety_wit_54 (programVariables := programVariables)
  proof_of_next_year_safety_wit_55 : next_year_safety_wit_55 (programVariables := programVariables)
  proof_of_next_year_safety_wit_56 : next_year_safety_wit_56 (programVariables := programVariables)
  proof_of_next_year_safety_wit_57 : next_year_safety_wit_57 (programVariables := programVariables)
  proof_of_next_year_safety_wit_58 : next_year_safety_wit_58 (programVariables := programVariables)
  proof_of_next_year_safety_wit_59 : next_year_safety_wit_59 (programVariables := programVariables)
  proof_of_next_year_safety_wit_60 : next_year_safety_wit_60 (programVariables := programVariables)
  proof_of_next_year_safety_wit_61 : next_year_safety_wit_61 (programVariables := programVariables)
  proof_of_next_year_safety_wit_62 : next_year_safety_wit_62 (programVariables := programVariables)
  proof_of_next_year_safety_wit_63 : next_year_safety_wit_63 (programVariables := programVariables)
  proof_of_next_year_safety_wit_64 : next_year_safety_wit_64 (programVariables := programVariables)
  proof_of_next_year_safety_wit_65 : next_year_safety_wit_65 (programVariables := programVariables)
  proof_of_next_year_safety_wit_66 : next_year_safety_wit_66 (programVariables := programVariables)
  proof_of_next_year_safety_wit_67 : next_year_safety_wit_67 (programVariables := programVariables)
  proof_of_next_year_safety_wit_68 : next_year_safety_wit_68 (programVariables := programVariables)
  proof_of_next_year_safety_wit_69 : next_year_safety_wit_69 (programVariables := programVariables)
  proof_of_next_year_safety_wit_70 : next_year_safety_wit_70 (programVariables := programVariables)
  proof_of_next_year_safety_wit_71 : next_year_safety_wit_71 (programVariables := programVariables)
  proof_of_next_year_safety_wit_72 : next_year_safety_wit_72 (programVariables := programVariables)
  proof_of_next_year_safety_wit_73 : next_year_safety_wit_73 (programVariables := programVariables)
  proof_of_next_year_safety_wit_74 : next_year_safety_wit_74 (programVariables := programVariables)
  proof_of_next_year_safety_wit_75 : next_year_safety_wit_75 (programVariables := programVariables)
  proof_of_next_year_safety_wit_76 : next_year_safety_wit_76 (programVariables := programVariables)
  proof_of_next_year_safety_wit_77 : next_year_safety_wit_77 (programVariables := programVariables)
  proof_of_next_year_safety_wit_78 : next_year_safety_wit_78 (programVariables := programVariables)
  proof_of_next_year_safety_wit_79 : next_year_safety_wit_79 (programVariables := programVariables)
  proof_of_next_year_safety_wit_80 : next_year_safety_wit_80 (programVariables := programVariables)
  proof_of_next_year_safety_wit_81 : next_year_safety_wit_81 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_1 : next_year_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_2 : next_year_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_3 : next_year_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_4 : next_year_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_5 : next_year_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_6 : next_year_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_7 : next_year_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_8 : next_year_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_9 : next_year_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_10 : next_year_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_11 : next_year_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_12 : next_year_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_next_year_partial_solve_wit_13 : next_year_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_next_year_safety_wit_22 : next_year_safety_wit_22 (programVariables := programVariables)
  proof_of_next_year_safety_wit_23 : next_year_safety_wit_23 (programVariables := programVariables)
  proof_of_next_year_safety_wit_24 : next_year_safety_wit_24 (programVariables := programVariables)
  proof_of_next_year_safety_wit_25 : next_year_safety_wit_25 (programVariables := programVariables)
  proof_of_next_year_safety_wit_26 : next_year_safety_wit_26 (programVariables := programVariables)
  proof_of_next_year_safety_wit_27 : next_year_safety_wit_27 (programVariables := programVariables)
  proof_of_next_year_safety_wit_35 : next_year_safety_wit_35 (programVariables := programVariables)
  proof_of_next_year_safety_wit_36 : next_year_safety_wit_36 (programVariables := programVariables)
  proof_of_next_year_safety_wit_37 : next_year_safety_wit_37 (programVariables := programVariables)
  proof_of_next_year_safety_wit_38 : next_year_safety_wit_38 (programVariables := programVariables)
  proof_of_next_year_safety_wit_39 : next_year_safety_wit_39 (programVariables := programVariables)
  proof_of_next_year_safety_wit_40 : next_year_safety_wit_40 (programVariables := programVariables)
  proof_of_next_year_entail_wit_1 : next_year_entail_wit_1 (programVariables := programVariables)
  proof_of_next_year_entail_wit_2_1 : next_year_entail_wit_2_1 (programVariables := programVariables)
  proof_of_next_year_entail_wit_2_2 : next_year_entail_wit_2_2 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_1 : next_year_entail_wit_3_1 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_2 : next_year_entail_wit_3_2 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_3 : next_year_entail_wit_3_3 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_4 : next_year_entail_wit_3_4 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_5 : next_year_entail_wit_3_5 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_6 : next_year_entail_wit_3_6 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_7 : next_year_entail_wit_3_7 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_8 : next_year_entail_wit_3_8 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_9 : next_year_entail_wit_3_9 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_10 : next_year_entail_wit_3_10 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_11 : next_year_entail_wit_3_11 (programVariables := programVariables)
  proof_of_next_year_entail_wit_3_12 : next_year_entail_wit_3_12 (programVariables := programVariables)
  proof_of_next_year_entail_wit_4_1 : next_year_entail_wit_4_1 (programVariables := programVariables)
  proof_of_next_year_entail_wit_4_2 : next_year_entail_wit_4_2 (programVariables := programVariables)
  proof_of_next_year_return_wit_1 : next_year_return_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal
