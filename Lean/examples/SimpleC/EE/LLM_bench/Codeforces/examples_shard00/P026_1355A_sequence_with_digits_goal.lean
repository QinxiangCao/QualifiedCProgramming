import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P026_1355A_sequence_with_digits_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def step_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) ,
  ((( &( "mx" ) )) # Int |->_)
  ** ((( &( "mn" ) )) # Int |-> (9))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def step_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) ,
  ((( &( "mn" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ (9 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 9) ”

noncomputable def step_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 ≠ (0 : Int))) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((x_2 ≠ (-9223372036854775808)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def step_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 ≠ (0 : Int))) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def step_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 ≠ (0 : Int))) ,
  ((( &( "d" ) )) # Int |-> ((signed_last_nbits ((Z.rem x_2 10)) (32))))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((x_2 ≠ (-9223372036854775808)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def step_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 ≠ (0 : Int))) ,
  ((( &( "d" ) )) # Int |-> ((signed_last_nbits ((Z.rem x_2 10)) (32))))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def step_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 = (0 : Int))) ,
  ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "mn" ) )) # Int |-> (mn))
  ** ((( &( "mx" ) )) # Int |-> (mx))
|--
  “ ((mn * mx) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (mn * mx)) ”

noncomputable def step_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1810000000000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= x) ” &&
  “ ((0 : Int) <= 9) ” &&
  “ (9 <= 9) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 9) ” &&
  “ (DigitScanState x x 9 (0 : Int)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) ,
  TT && emp 
|--
  “ (DigitScanState x x 9 (0 : Int)) ”
  &&  emp
)

noncomputable def step_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) ,
  (DigitScanState x x 9 (0 : Int))

noncomputable def step_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1810000000000000000) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem x_2 10)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= 9) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem x_2 10)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= 9) ” &&
  “ (DigitScanState x (Z.quot x_2 10) (signed_last_nbits ((Z.rem x_2 10)) (32)) (signed_last_nbits ((Z.rem x_2 10)) (32))) ”
  &&  emp
) ∨
(
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (DigitScanState x (Z.quot x_2 10) (signed_last_nbits ((Z.rem x_2 10)) (32)) (signed_last_nbits ((Z.rem x_2 10)) (32))) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ”
  &&  emp
)

noncomputable def step_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  (DigitScanState x (Z.quot x_2 10) (signed_last_nbits ((Z.rem x_2 10)) (32)) (signed_last_nbits ((Z.rem x_2 10)) (32)))

noncomputable def step_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((Z.quot x_2 10) <= x)

noncomputable def step_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.quot x_2 10))

noncomputable def step_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1810000000000000000) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= mn) ” &&
  “ (mn <= 9) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem x_2 10)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= 9) ” &&
  “ (DigitScanState x (Z.quot x_2 10) mn (signed_last_nbits ((Z.rem x_2 10)) (32))) ”
  &&  emp
) ∨
(
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (DigitScanState x (Z.quot x_2 10) mn (signed_last_nbits ((Z.rem x_2 10)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= 9) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ”
  &&  emp
)

noncomputable def step_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  (DigitScanState x (Z.quot x_2 10) mn (signed_last_nbits ((Z.rem x_2 10)) (32)))

noncomputable def step_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= 9)

noncomputable def step_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((Z.quot x_2 10) <= x)

noncomputable def step_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) > mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.quot x_2 10))

noncomputable def step_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1810000000000000000) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem x_2 10)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= 9) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 9) ” &&
  “ (DigitScanState x (Z.quot x_2 10) (signed_last_nbits ((Z.rem x_2 10)) (32)) mx) ”
  &&  emp
) ∨
(
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (DigitScanState x (Z.quot x_2 10) (signed_last_nbits ((Z.rem x_2 10)) (32)) mx) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem x_2 10)) (32))) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ”
  &&  emp
)

noncomputable def step_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  (DigitScanState x (Z.quot x_2 10) (signed_last_nbits ((Z.rem x_2 10)) (32)) mx)

noncomputable def step_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem x_2 10)) (32)))

noncomputable def step_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((Z.quot x_2 10) <= x)

noncomputable def step_entail_wit_2_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.quot x_2 10))

noncomputable def step_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1810000000000000000) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= mn) ” &&
  “ (mn <= 9) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 9) ” &&
  “ (DigitScanState x (Z.quot x_2 10) mn mx) ”
  &&  emp
) ∨
(
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (DigitScanState x (Z.quot x_2 10) mn mx) ” &&
  “ ((Z.quot x_2 10) <= x) ” &&
  “ ((0 : Int) <= (Z.quot x_2 10)) ”
  &&  emp
)

noncomputable def step_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  (DigitScanState x (Z.quot x_2 10) mn mx)

noncomputable def step_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((Z.quot x_2 10) <= x)

noncomputable def step_entail_wit_2_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((Z.rem x_2 10)) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : ((0 : Int) <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : ((0 : Int) <= mn)) (PreH8 : (mn <= 9)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx)) (PreH12 : (x_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.quot x_2 10))

noncomputable def step_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 = (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= (mn * mx)) ” &&
  “ ((mn * mx) <= 81) ” &&
  “ (DigitRecurrenceStep x (x + (mn * mx))) ”
  &&  emp
) ∨
(
forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (DigitRecurrenceStep x (x + (mn * mx))) ”
  &&  emp
)

noncomputable def step_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (mn : Int) (mx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : ((0 : Int) <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : ((0 : Int) <= mn)) (PreH6 : (mn <= 9)) (PreH7 : ((0 : Int) <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx)) (PreH10 : (x_2 = (0 : Int))) ,
  (DigitRecurrenceStep x (x + (mn * mx)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) ,
forall (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)) ,
  ((( &( "i" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  ((( &( "add" ) )) # Int64 |-> (retval))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
|--
  “ ((a_2 + retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a_2 + retval)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "a" ) )) # Int64 |-> ((a_2 + retval)))
|--
  “ ((i + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "a" ) )) # Int64 |-> ((a_2 + retval)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a1 : Int) (a : Int) (k : Int) ,
forall (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)) ,
  TT && emp 
|--
  “ (a = a1) ” &&
  “ (1 <= a1) ” &&
  “ (a1 <= 1000000000000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 10000000000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= k) ” &&
  “ (a1 <= a) ” &&
  “ (a <= (a1 + (81 * (1 - 1)))) ” &&
  “ (a <= 1810000000000000000) ” &&
  “ (SequencePrefix a1 1 a) ”
  &&  emp
) ∨
(
forall (a1 : Int) (a : Int) (k : Int) ,
forall (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)) ,
  TT && emp 
|--
  “ (SequencePrefix a1 1 a1) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) ,
forall (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)) ,
  (SequencePrefix a1 1 a1)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  TT && emp 
|--
  “ (a = a1) ” &&
  “ (1 <= a1) ” &&
  “ (a1 <= 1000000000000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 10000000000000000) ” &&
  “ (1 <= i) ” &&
  “ (i < k) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (a1 <= a_2) ” &&
  “ (a_2 <= (a1 + (81 * (i - 1)))) ” &&
  “ (a_2 <= 1810000000000000000) ” &&
  “ (SequencePrefix a1 i a_2) ” &&
  “ (Spec a1 k a_2) ”
  &&  emp
) ∨
(
forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  TT && emp 
|--
  “ (Spec a1 k a_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  (Spec a1 k a_2)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  TT && emp 
|--
  “ (a = a1) ” &&
  “ (1 <= a1) ” &&
  “ (a1 <= 1000000000000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 10000000000000000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ (a1 <= (a_2 + retval)) ” &&
  “ ((a_2 + retval) <= (a1 + (81 * ((i + 1) - 1)))) ” &&
  “ ((a_2 + retval) <= 1810000000000000000) ” &&
  “ (SequencePrefix a1 (i + 1) (a_2 + retval)) ”
  &&  emp
) ∨
(
forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  TT && emp 
|--
  “ (SequencePrefix a1 (i + 1) (a_2 + retval)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval))) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2)) ,
  (SequencePrefix a1 (i + 1) (a_2 + retval))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2)) ,
  TT && emp 
|--
  “ (Spec a1 k a_2) ”
  &&  emp
) ∨
(
forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2)) ,
  TT && emp 
|--
  “ (Spec a1 k a_2) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2)) ,
  (Spec a1 k a_2)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (add : Int) (a_2 : Int) ,
forall (PreH1 : (a = a1)) (PreH2 : (1 <= a1)) (PreH3 : (a1 <= 1000000000000000000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 10000000000000000)) (PreH6 : (1 <= i)) (PreH7 : (i < k)) (PreH8 : (add = (0 : Int))) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2)) (PreH13 : (Spec a1 k a_2)) ,
  TT && emp 
|--
  “ (Spec a1 k a_2) ”
  &&  emp

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a1 : Int) (a : Int) (k : Int) (i : Int) (a_2 : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1))))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2)) ,
  TT && emp 
|--
  “ (1 <= a_2) ” &&
  “ (a_2 <= 1810000000000000000) ” &&
  “ (i < k) ” &&
  “ (a = a1) ” &&
  “ (1 <= a1) ” &&
  “ (a1 <= 1000000000000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 10000000000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= k) ” &&
  “ (a1 <= a_2) ” &&
  “ (a_2 <= (a1 + (81 * (i - 1)))) ” &&
  “ (a_2 <= 1810000000000000000) ” &&
  “ (SequencePrefix a1 i a_2) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_step_safety_wit_1 : step_safety_wit_1 (programVariables := programVariables)
  proof_of_step_safety_wit_2 : step_safety_wit_2 (programVariables := programVariables)
  proof_of_step_safety_wit_3 : step_safety_wit_3 (programVariables := programVariables)
  proof_of_step_safety_wit_4 : step_safety_wit_4 (programVariables := programVariables)
  proof_of_step_safety_wit_5 : step_safety_wit_5 (programVariables := programVariables)
  proof_of_step_safety_wit_6 : step_safety_wit_6 (programVariables := programVariables)
  proof_of_step_safety_wit_7 : step_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_step_entail_wit_1 : step_entail_wit_1 (programVariables := programVariables)
  proof_of_step_entail_wit_2_1 : step_entail_wit_2_1 (programVariables := programVariables)
  proof_of_step_entail_wit_2_2 : step_entail_wit_2_2 (programVariables := programVariables)
  proof_of_step_entail_wit_2_3 : step_entail_wit_2_3 (programVariables := programVariables)
  proof_of_step_entail_wit_2_4 : step_entail_wit_2_4 (programVariables := programVariables)
  proof_of_step_return_wit_1 : step_return_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_goal
