import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P041_1538F_interesting_function_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def changed_upto_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def changed_upto_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)) ,
  ((( &( "p" ) )) # Int64 |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def changed_upto_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Z.quot x p))))
|--
  “ ((p * 10) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (p * 10)) ”

noncomputable def changed_upto_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Z.quot x p))))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def changed_upto_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + (Z.quot x p)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot x p))) ”
) ∨
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + (Z.quot x p)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot x p))) ”
)

noncomputable def changed_upto_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + (Z.quot x p)) <= 9223372036854775807) ”

noncomputable def changed_upto_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((-9223372036854775808) <= (total + (Z.quot x p))) ”

noncomputable def changed_upto_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((x ≠ (-9223372036854775808)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def changed_upto_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 10000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1111111111) ” &&
  “ (DecimalPlacePrefix x 1 (0 : Int)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ (DecimalPlacePrefix x 1 (0 : Int)) ”
  &&  emp
)

noncomputable def changed_upto_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)) ,
  (DecimalPlacePrefix x 1 (0 : Int))

noncomputable def changed_upto_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (1 <= (p * 10)) ” &&
  “ ((p * 10) <= 10000000000) ” &&
  “ ((0 : Int) <= (total + (Z.quot x p))) ” &&
  “ ((total + (Z.quot x p)) <= 1111111111) ” &&
  “ (DecimalPlacePrefix x (p * 10) (total + (Z.quot x p))) ”
  &&  emp
) ∨
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ (DecimalPlacePrefix x (p * 10) (total + (Z.quot x p))) ” &&
  “ ((total + (Z.quot x p)) <= 1111111111) ” &&
  “ ((0 : Int) <= (total + (Z.quot x p))) ”
  &&  emp
)

noncomputable def changed_upto_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  (DecimalPlacePrefix x (p * 10) (total + (Z.quot x p)))

noncomputable def changed_upto_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((total + (Z.quot x p)) <= 1111111111)

noncomputable def changed_upto_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((0 : Int) <= (total + (Z.quot x p)))

noncomputable def changed_upto_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ ((0 : Int) <= total) ” &&
  “ (total <= 1111111111) ” &&
  “ (DecimalPrefixTotal x total) ”
  &&  emp
) ∨
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ (DecimalPrefixTotal x total) ”
  &&  emp
)

noncomputable def changed_upto_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  (DecimalPrefixTotal x total)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval)) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)) ,
  ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((retval - retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval - retval_2)) ”

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval)) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval)) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval)) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib.Spec  l r (retval - retval_2))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) ,
forall (PreH1 : (1 <= l)) (PreH2 : (l < r)) (PreH3 : (r <= 1000000000)) ,
  TT && emp 
|--
  “ (1 <= r) ” &&
  “ (r <= 1000000000) ” &&
  “ (1 <= l) ” &&
  “ (l < r) ” &&
  “ (r <= 1000000000) ”
  &&  emp

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1111111111)) (PreH3 : (DecimalPrefixTotal r retval)) (PreH4 : (1 <= l)) (PreH5 : (l < r)) (PreH6 : (r <= 1000000000)) ,
  TT && emp 
|--
  “ (1 <= l) ” &&
  “ (l <= 1000000000) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 1111111111) ” &&
  “ (DecimalPrefixTotal r retval) ” &&
  “ (1 <= l) ” &&
  “ (l < r) ” &&
  “ (r <= 1000000000) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_changed_upto_safety_wit_1 : changed_upto_safety_wit_1 (programVariables := programVariables)
  proof_of_changed_upto_safety_wit_2 : changed_upto_safety_wit_2 (programVariables := programVariables)
  proof_of_changed_upto_safety_wit_3 : changed_upto_safety_wit_3 (programVariables := programVariables)
  proof_of_changed_upto_safety_wit_4 : changed_upto_safety_wit_4 (programVariables := programVariables)
  proof_of_changed_upto_safety_wit_6 : changed_upto_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_changed_upto_safety_wit_5 : changed_upto_safety_wit_5 (programVariables := programVariables)
  proof_of_changed_upto_entail_wit_1 : changed_upto_entail_wit_1 (programVariables := programVariables)
  proof_of_changed_upto_entail_wit_2 : changed_upto_entail_wit_2 (programVariables := programVariables)
  proof_of_changed_upto_return_wit_1 : changed_upto_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal
