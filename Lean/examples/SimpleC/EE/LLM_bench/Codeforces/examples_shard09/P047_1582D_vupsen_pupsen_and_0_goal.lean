import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P047_1582D_vupsen_pupsen_and_0_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def llabs_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ (x ≠ (-9223372036854775808)) ”

noncomputable def llabs_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : ((-10000) <= x)) (PreH2 : (x <= 10000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def llabs_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
)

noncomputable def llabs_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)) ,
  ((-x) = (Z.abs (x)))

noncomputable def llabs_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
)

noncomputable def llabs_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-10000) <= x)) (PreH3 : (x <= 10000)) ,
  (x = (Z.abs (x)))

noncomputable def gcdll_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((( &( "r" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
|--
  “ ((a_2 ≠ (-9223372036854775808)) ∨ (b_2 ≠ (-1))) ” &&
  “ (b_2 ≠ (0 : Int)) ”

noncomputable def gcdll_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def gcdll_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a_2 < (0 : Int))) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = (0 : Int))) ,
  ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
|--
  “ False ”

noncomputable def gcdll_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (1 <= a)) (PreH2 : (a <= 10000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 10000)) ,
  TT && emp 
|--
  “ (1 <= a) ” &&
  “ (a <= 10000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10000) ” &&
  “ ((GcdValue (a) (b)) = (GcdValue (a) (b))) ”
  &&  emp

noncomputable def gcdll_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= b_2) ” &&
  “ (b_2 <= 10000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 10000) ” &&
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ” &&
  “ ((Z.rem a_2 b_2) <= 10000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ”
  &&  emp
)

noncomputable def gcdll_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b)))

noncomputable def gcdll_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((Z.rem a_2 b_2) <= 10000)

noncomputable def gcdll_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 10000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 10000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem a_2 b_2))

noncomputable def gcdll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a_2 >= (0 : Int))) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a_2 >= (0 : Int))) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
)

noncomputable def gcdll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (a_2 >= (0 : Int))) (PreH2 : (1 <= a_2)) (PreH3 : (a_2 <= 10000)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= 10000)) (PreH6 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH7 : (b_2 = (0 : Int))) ,
  (a_2 = (GcdValue (a) (b)))

noncomputable def pair_fill_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pair_fill_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ ((b ≠ (-9223372036854775808)) ∨ (retval_3 ≠ (-1))) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
) ∨
(
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ ((b ≠ (-9223372036854775808)) ∨ (retval_3 ≠ (-1))) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
)

noncomputable def pair_fill_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ ((b ≠ (-9223372036854775808)) ∨ (retval_3 ≠ (-1))) ”

noncomputable def pair_fill_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ (retval_3 ≠ (0 : Int)) ”

noncomputable def pair_fill_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
  ** (int64Array.undef_seg out 1 2)
  ** ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pair_fill_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
  ** (int64Array.undef_seg out 1 2)
  ** ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (((-a) ≠ (-9223372036854775808)) ∨ (retval_3 ≠ (-1))) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
) ∨
(
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
  ** (int64Array.undef_seg out 1 2)
  ** ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (((-a) ≠ (-9223372036854775808)) ∨ (retval_3 ≠ (-1))) ” &&
  “ (retval_3 ≠ (0 : Int)) ”
)

noncomputable def pair_fill_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
  ** (int64Array.undef_seg out 1 2)
  ** ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (((-a) ≠ (-9223372036854775808)) ∨ (retval_3 ≠ (-1))) ”

noncomputable def pair_fill_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
  ** (int64Array.undef_seg out 1 2)
  ** ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (retval_3 ≠ (0 : Int)) ”

noncomputable def pair_fill_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
  ** (int64Array.undef_seg out 1 2)
  ** ((( &( "g" ) )) # Int64 |-> (retval_3))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (a ≠ (-9223372036854775808)) ”

noncomputable def pair_fill_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + (1 * sizeof(INT64)))) # Int64 |-> ((Z.quot (-a) retval_3)))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
|--
  EX pair_out : (List Int),
  “ (OutputPrefix (a :: (b :: (@List.nil Int))) pair_out (0 : Int)) ”
  &&  (int64Array.full out 2 pair_out)
) ∨
(
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : ((Z.quot b retval_3) <= 9223372036854775807)) (PreH2 : ((Z.quot (-a) retval_3) <= 9223372036854775807)) (PreH3 : ((Z.quot b retval_3) >= (-9223372036854775808))) (PreH4 : ((Z.quot (-a) retval_3) >= (-9223372036854775808))) (PreH5 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH6 : (retval_2 = (Z.abs (b)))) (PreH7 : (retval = (Z.abs (a)))) (PreH8 : ((-10000) <= a)) (PreH9 : (a <= 10000)) (PreH10 : (a ≠ (0 : Int))) (PreH11 : ((-10000) <= b)) (PreH12 : (b <= 10000)) (PreH13 : (b ≠ (0 : Int))) ,
  (((out + (1 * sizeof(INT64)))) # Int64 |-> ((Z.quot (-a) retval_3)))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
|--
  EX pair_out : (List Int),
  “ (OutputPrefix (a :: (b :: (@List.nil Int))) pair_out (0 : Int)) ”
  &&  (int64Array.full out 2 pair_out)
)

noncomputable def pair_fill_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) ,
forall (PreH1 : ((-10000) <= a)) (PreH2 : (a <= 10000)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : ((-10000) <= b)) (PreH5 : (b <= 10000)) (PreH6 : (b ≠ (0 : Int))) ,
  (int64Array.undef_full out 2)
|--
  “ ((-10000) <= a) ” &&
  “ (a <= 10000) ” &&
  “ ((-10000) <= a) ” &&
  “ (a <= 10000) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ ((-10000) <= b) ” &&
  “ (b <= 10000) ” &&
  “ (b ≠ (0 : Int)) ”
  &&  (int64Array.undef_full out 2)

noncomputable def pair_fill_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (a)))) (PreH2 : ((-10000) <= a)) (PreH3 : (a <= 10000)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : ((-10000) <= b)) (PreH6 : (b <= 10000)) (PreH7 : (b ≠ (0 : Int))) ,
  (int64Array.undef_full out 2)
|--
  “ ((-10000) <= b) ” &&
  “ (b <= 10000) ” &&
  “ (retval = (Z.abs (a))) ” &&
  “ ((-10000) <= a) ” &&
  “ (a <= 10000) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ ((-10000) <= b) ” &&
  “ (b <= 10000) ” &&
  “ (b ≠ (0 : Int)) ”
  &&  (int64Array.undef_full out 2)

noncomputable def pair_fill_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (b)))) (PreH2 : (retval = (Z.abs (a)))) (PreH3 : ((-10000) <= a)) (PreH4 : (a <= 10000)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : ((-10000) <= b)) (PreH7 : (b <= 10000)) (PreH8 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ (retval_2 <= 10000) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval <= 10000) ” &&
  “ (1 <= retval) ”
) ∨
(
forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (b <= 9223372036854775807)) (PreH2 : (a <= 9223372036854775807)) (PreH3 : (b >= (-9223372036854775808))) (PreH4 : (a >= (-9223372036854775808))) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a ≠ (0 : Int))) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ (1 <= retval) ” &&
  “ (retval <= 10000) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= 10000) ”
)

noncomputable def pair_fill_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (b <= 9223372036854775807)) (PreH2 : (a <= 9223372036854775807)) (PreH3 : (b >= (-9223372036854775808))) (PreH4 : (a >= (-9223372036854775808))) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a ≠ (0 : Int))) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ (1 <= retval) ”

noncomputable def pair_fill_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (b <= 9223372036854775807)) (PreH2 : (a <= 9223372036854775807)) (PreH3 : (b >= (-9223372036854775808))) (PreH4 : (a >= (-9223372036854775808))) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a ≠ (0 : Int))) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ (retval <= 10000) ”

noncomputable def pair_fill_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (b <= 9223372036854775807)) (PreH2 : (a <= 9223372036854775807)) (PreH3 : (b >= (-9223372036854775808))) (PreH4 : (a >= (-9223372036854775808))) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a ≠ (0 : Int))) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ (1 <= retval_2) ”

noncomputable def pair_fill_partial_solve_wit_3_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (b <= 9223372036854775807)) (PreH2 : (a <= 9223372036854775807)) (PreH3 : (b >= (-9223372036854775808))) (PreH4 : (a >= (-9223372036854775808))) (PreH5 : (retval_2 = (Z.abs (b)))) (PreH6 : (retval = (Z.abs (a)))) (PreH7 : ((-10000) <= a)) (PreH8 : (a <= 10000)) (PreH9 : (a ≠ (0 : Int))) (PreH10 : ((-10000) <= b)) (PreH11 : (b <= 10000)) (PreH12 : (b ≠ (0 : Int))) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 2)
|--
  “ (retval_2 <= 10000) ”

noncomputable def pair_fill_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (b)))) (PreH2 : (retval = (Z.abs (a)))) (PreH3 : ((-10000) <= a)) (PreH4 : (a <= 10000)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : ((-10000) <= b)) (PreH7 : (b <= 10000)) (PreH8 : (b ≠ (0 : Int))) ,
  (int64Array.undef_full out 2)
|--
  “ (1 <= retval) ” &&
  “ (retval <= 10000) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= 10000) ” &&
  “ (retval_2 = (Z.abs (b))) ” &&
  “ (retval = (Z.abs (a))) ” &&
  “ ((-10000) <= a) ” &&
  “ (a <= 10000) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ ((-10000) <= b) ” &&
  “ (b <= 10000) ” &&
  “ (b ≠ (0 : Int)) ”
  &&  (int64Array.undef_full out 2)

noncomputable def pair_fill_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  pair_fill_partial_solve_wit_3_pure (programVariables := programVariables) -> pair_fill_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def pair_fill_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (int64Array.undef_full out 2)
|--
  “ (retval_3 = (GcdValue (retval) (retval_2))) ” &&
  “ (retval_2 = (Z.abs (b))) ” &&
  “ (retval = (Z.abs (a))) ” &&
  “ ((-10000) <= a) ” &&
  “ (a <= 10000) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ ((-10000) <= b) ” &&
  “ (b <= 10000) ” &&
  “ (b ≠ (0 : Int)) ”
  &&  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out 1 2)

noncomputable def pair_fill_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (GcdValue (retval) (retval_2)))) (PreH2 : (retval_2 = (Z.abs (b)))) (PreH3 : (retval = (Z.abs (a)))) (PreH4 : ((-10000) <= a)) (PreH5 : (a <= 10000)) (PreH6 : (a ≠ (0 : Int))) (PreH7 : ((-10000) <= b)) (PreH8 : (b <= 10000)) (PreH9 : (b ≠ (0 : Int))) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))
  ** (int64Array.undef_seg out 1 2)
|--
  “ (retval_3 = (GcdValue (retval) (retval_2))) ” &&
  “ (retval_2 = (Z.abs (b))) ” &&
  “ (retval = (Z.abs (a))) ” &&
  “ ((-10000) <= a) ” &&
  “ (a <= 10000) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ ((-10000) <= b) ” &&
  “ (b <= 10000) ” &&
  “ (b ≠ (0 : Int)) ”
  &&  (((out + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.quot b retval_3)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "start" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ ((n ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  ((( &( "z" ) )) # Int64 |->_)
  ** (intArray.full a n values)
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  ((( &( "y" ) )) # Int64 |->_)
  ** (intArray.full a n values)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int)))) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (int64Array.undef_seg b 1 n)
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (int64Array.undef_seg b (1 + 1) n)
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (int64Array.undef_seg b (1 + 1) n)
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (-9223372036854775808)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (int64Array.undef_seg b (1 + 1) n)
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int)))) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int)))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** (int64Array.undef_seg b 1 n)
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ ((x + z) ≠ (-9223372036854775808)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ ((x + z) ≠ (-9223372036854775808)) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ ((x + z) ≠ (-9223372036854775808)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ ((x + z) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x + z)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ ((x + z) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x + z)) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ ((x + z) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ ((-9223372036854775808) <= (x + z)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (int64Array.undef_full b n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (((Znth 1 values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (-9223372036854775808)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (((Znth 1 values (0 : Int)) + (Znth 2 values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth 1 values (0 : Int)) + (Znth 2 values (0 : Int)))) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.undef_seg b ((1 + 1) + 1) n)
  ** (((b + (2 * sizeof(INT64)))) # Int64 |-> ((-((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))))))
  ** (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  (int64Array.seg b (0 : Int) (1 + 1) ((y :: (@List.nil Int)) ++ ((-(x + z)) :: (@List.nil Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** (intArray.full a n values)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) ((-((Znth 1 values (0 : Int)) + (Znth 2 values (0 : Int))))))) (((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** ((( &( "y" ) )) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** ((( &( "x" ) )) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : (i <= n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ ((i + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 2)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ ((i + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 2)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) ,
  ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (int64Array.undef_full b n)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (3 <= n) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (3 <= n)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_seg b 1 n ((@replace_Znth (Option Int)) ((2 - 1)) (((@Option.some Int) ((Znth 1 values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) ((n - 1))))))
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ ((Znth (0 : Int) values (0 : Int)) = (Znth (0 : Int) values (0 : Int))) ” &&
  “ ((Znth 1 values (0 : Int)) = (Znth 1 values (0 : Int))) ” &&
  “ ((Znth 2 values (0 : Int)) = (Znth 2 values (0 : Int))) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int)) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 ((Znth 1 values (0 : Int)) :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 ((Znth 1 values (0 : Int)) :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) ,
forall (PreH1 : ((Znth 1 values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth 1 values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int))) (PreH4 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH5 : (3 <= n)) (PreH6 : ((0 : Int) <= INT_MAX)) (PreH7 : ((0 : Int) >= INT_MIN)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100000)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_seg b 1 n ((@replace_Znth (Option Int)) ((2 - 1)) (((@Option.some Int) ((Znth 1 values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) ((n - 1))))))
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 1 values (0 : Int))))
|--
  (int64Array.seg b (0 : Int) 1 ((Znth 1 values (0 : Int)) :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 ((Znth 1 values (0 : Int)) :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
)

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (b : Int) ,
forall (PreH1 : ((Znth 1 values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth 1 values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int))) (PreH4 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH5 : (3 <= n)) (PreH6 : ((0 : Int) <= INT_MAX)) (PreH7 : ((0 : Int) >= INT_MIN)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100000)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_seg b 1 n ((@replace_Znth (Option Int)) ((2 - 1)) (((@Option.some Int) ((Znth 1 values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) ((n - 1))))))
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 1 values (0 : Int))))
|--
  (int64Array.seg b (0 : Int) 1 ((Znth 1 values (0 : Int)) :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 ((Znth 1 values (0 : Int)) :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.undef_seg b ((1 + 1) + 1) n)
  ** (((b + (2 * sizeof(INT64)))) # Int64 |-> ((-((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))))))
  ** (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (3 = 3) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (3 <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem 3 2)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (3) (values)) written (Z.quot (10000 * 3) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 3 written)
  ** (int64Array.undef_seg b 3 n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) ,
forall (PreH1 : ((Znth 2 values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((-((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int)))) <= 9223372036854775807)) (PreH3 : ((Znth 2 values (0 : Int)) >= (-9223372036854775808))) (PreH4 : ((-((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int)))) >= (-9223372036854775808))) (PreH5 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH6 : (3 <= n)) (PreH7 : ((0 : Int) <= INT_MAX)) (PreH8 : ((0 : Int) >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + (2 * sizeof(INT64)))) # Int64 |-> ((-((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))))))
  ** (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (3 <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem 3 2)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (3) (values)) written (Z.quot (10000 * 3) 3)) ”
  &&  (int64Array.seg b (0 : Int) 3 written)
)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  (int64Array.seg b (0 : Int) (1 + 1) ((y :: (@List.nil Int)) ++ ((-(x + z)) :: (@List.nil Int))))
  ** (intArray.full a n values)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (3 = 3) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (3 <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem 3 2)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (3) (values)) written (Z.quot (10000 * 3) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 3 written)
  ** (int64Array.undef_seg b 3 n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  (int64Array.seg b (0 : Int) (1 + 1) ((y :: (@List.nil Int)) ++ ((-(x + z)) :: (@List.nil Int))))
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (3 <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem 3 2)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (3) (values)) written (Z.quot (10000 * 3) 3)) ”
  &&  (int64Array.seg b (0 : Int) 3 written)
)

noncomputable def solver_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) ((-((Znth 1 values (0 : Int)) + (Znth 2 values (0 : Int))))))) (((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))))
  ** (intArray.full a n values)
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (3 = 3) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (3 <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem 3 2)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (3) (values)) written (Z.quot (10000 * 3) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 3 written)
  ** (int64Array.undef_seg b 3 n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) ((-((Znth 1 values (0 : Int)) + (Znth 2 values (0 : Int))))))) (((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))))
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (3 <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem 3 2)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (3) (values)) written (Z.quot (10000 * 3) 3)) ”
  &&  (int64Array.seg b (0 : Int) 3 written)
  ** (int64Array.undef_seg b 3 n)
)

noncomputable def solver_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) = (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem (0 : Int) 2)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) written (Z.quot (10000 * (0 : Int)) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) (0 : Int) written)
  ** (int64Array.undef_seg b (0 : Int) n)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) = (0 : Int))) ,
  TT && emp 
|--
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) (@List.nil Int) (Z.quot (10000 * (0 : Int)) 3)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) = (0 : Int))) ,
  (OutputPrefix ((@sublist Int) ((0 : Int)) ((0 : Int)) (values)) (@List.nil Int) (Z.quot (10000 * (0 : Int)) 3))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= n)) (PreH8 : ((Z.rem n 2) = (Z.rem start 2))) (PreH9 : (OutputPrefix ((@sublist Int) ((0 : Int)) (start) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) start written)
  ** (int64Array.undef_seg b start n)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= start) ” &&
  “ (start <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (start - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (start) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) start written_2)
  ** (int64Array.undef_seg b start n)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= n)) (PreH8 : ((Z.rem n 2) = (Z.rem start 2))) (PreH9 : (OutputPrefix ((@sublist Int) ((0 : Int)) (start) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) start written)
  ** (int64Array.undef_seg b start n)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = 3) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= start) ” &&
  “ (start <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (start - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (start) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) start written_2)
  ** (int64Array.undef_seg b start n)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written_2)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.undef_seg b i n)
|--
  (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
)

noncomputable def solver_entail_wit_5_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.undef_seg b i n)
|--
  (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = 3) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written_2)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.undef_seg b i n)
|--
  (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
)

noncomputable def solver_entail_wit_5_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.undef_seg b i n)
|--
  (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem ((i + 2) - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) ((i + 2)) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) (i + 2) written_2)
  ** (int64Array.undef_seg b (i + 2) n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (int64Array.seg b (0 : Int) i written)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem ((i + 2) - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) ((i + 2)) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (int64Array.seg b (0 : Int) (i + 2) written_2)
)

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = 3) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem ((i + 2) - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) ((i + 2)) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) (i + 2) written_2)
  ** (int64Array.undef_seg b (i + 2) n)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) (pair_out : (List Int)) ,
forall (PreH1 : (OutputPrefix ((Znth i values (0 : Int)) :: ((Znth (i + 1) values (0 : Int)) :: (@List.nil Int))) pair_out (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.full (b + (i * sizeof(INT64))) 2 pair_out)
  ** (int64Array.seg b (0 : Int) i written)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = 3) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem ((i + 2) - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) ((i + 2)) (values)) written_2 (Z.quot (10000 * start) 3)) ”
  &&  (int64Array.seg b (0 : Int) (i + 2) written_2)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  EX out : (List Int),
  “ (Spec values out) ”
  &&  (intArray.full a n values)
  ** (int64Array.full b n out)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = (0 : Int))) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  EX out : (List Int),
  “ (Spec values out) ”
  &&  (int64Array.full b n out)
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  EX out : (List Int),
  “ (Spec values out) ”
  &&  (intArray.full a n values)
  ** (int64Array.full b n out)
) ∨
(
forall (values : (List Int)) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH6 : (start = 3)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= i)) (PreH9 : (i <= n)) (PreH10 : ((Z.rem n 2) = (Z.rem start 2))) (PreH11 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH12 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b i n)
|--
  EX out : (List Int),
  “ (Spec values out) ”
  &&  (int64Array.full b n out)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((a + (2 * sizeof(INT)))) # Int |-> ((Znth 2 values (0 : Int))))
  ** (intArray.missing_i a 2 (0 : Int) n values)
  ** (int64Array.undef_full b n)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((a + (1 * sizeof(INT)))) # Int |-> ((Znth 1 values (0 : Int))))
  ** (intArray.missing_i a 1 (0 : Int) n values)
  ** (int64Array.undef_full b n)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : ((0 : Int) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) values (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n values)
  ** (int64Array.undef_full b n)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg b 1 n)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (int64Array.undef_seg b 1 n)
  ** (intArray.full a n values)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg b (1 + 1) n)
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (int64Array.undef_seg b (1 + 1) n)
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + (2 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i b 2 (1 + 1) n)
  ** (((b + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 2 values (0 : Int))))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg b 1 n)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** (int64Array.undef_seg b 1 n)
  ** (intArray.full a n values)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + (2 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i b 2 1 n)
  ** (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth 1 values (0 : Int))))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (start : Int) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (start = (0 : Int))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : ((Z.rem n 2) ≠ (0 : Int))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH7 : (x = (Znth (0 : Int) values (0 : Int)))) (PreH8 : (y = (Znth 1 values (0 : Int)))) (PreH9 : (z = (Znth 2 values (0 : Int)))) (PreH10 : ((x + y) = (0 : Int))) (PreH11 : ((x + z) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 1 2)
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)
|--
  “ (start = (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (x = (Znth (0 : Int) values (0 : Int))) ” &&
  “ (y = (Znth 1 values (0 : Int))) ” &&
  “ (z = (Znth 2 values (0 : Int))) ” &&
  “ ((x + y) = (0 : Int)) ” &&
  “ ((x + z) ≠ (0 : Int)) ”
  &&  (((b + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) 1 (y :: (@List.nil Int)))
  ** (int64Array.seg b 2 3 (y :: (@List.nil Int)))
  ** (int64Array.undef_seg b 3 n)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (int64Array.undef_full b n)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int)) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i b 1 (0 : Int) n)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))
  ** (intArray.full a n values)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int)) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + (2 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.mixed_missing_i b 2 (0 : Int) n ((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) ,
forall (PreH1 : (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int))) (PreH2 : (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int))) (PreH3 : (3 <= n)) (PreH4 : ((0 : Int) <= INT_MAX)) (PreH5 : ((0 : Int) >= INT_MIN)) (PreH6 : (2 <= n)) (PreH7 : (n <= 100000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int))))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : ((Z.rem n 2) ≠ (0 : Int))) ,
  (int64Array.mixed_full b n ((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))
  ** (intArray.full a n values)
|--
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 2 values (0 : Int))) = (0 : Int)) ” &&
  “ (((Znth (0 : Int) values (0 : Int)) + (Znth 1 values (0 : Int))) = (0 : Int)) ” &&
  “ (3 <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((0 : Int) >= INT_MIN) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)) ∧ ((Znth i values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((Z.rem n 2) ≠ (0 : Int)) ”
  &&  (((b + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.mixed_missing_i b (0 : Int) (0 : Int) n ((@replace_Znth (Option Int)) (2) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@replace_Znth (Option Int)) (1) (((@Option.some Int) ((Znth (0 : Int) values (0 : Int))))) (((@repeat_Z (Option Int)) ((@Option.none Int)) (n)))))))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3)) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3)) ”
  &&  (((a + ((i + 1) * sizeof(INT)))) # Int |-> ((Znth (i + 1) values (0 : Int))))
  ** (intArray.missing_i a (i + 1) (0 : Int) n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = 3) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3)) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = 3) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3)) ”
  &&  (((a + ((i + 1) * sizeof(INT)))) # Int |-> ((Znth (i + 1) values (0 : Int))))
  ** (intArray.missing_i a (i + 1) (0 : Int) n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = (0 : Int))) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ ((-10000) <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 10000) ” &&
  “ ((Znth i values (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((-10000) <= (Znth (i + 1) values (0 : Int))) ” &&
  “ ((Znth (i + 1) values (0 : Int)) <= 10000) ” &&
  “ ((Znth (i + 1) values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = (0 : Int)) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3)) ”
  &&  (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (b : Int) (written : (List Int)) (start : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int))))) (PreH5 : (start = 3)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : ((Z.rem n 2) = (Z.rem start 2))) (PreH10 : ((Z.rem (i - start) 2) = (0 : Int))) (PreH11 : (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3))) ,
  (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (int64Array.undef_seg b (i + 2) n)
|--
  “ ((-10000) <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 10000) ” &&
  “ ((Znth i values (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((-10000) <= (Znth (i + 1) values (0 : Int))) ” &&
  “ ((Znth (i + 1) values (0 : Int)) <= 10000) ” &&
  “ ((Znth (i + 1) values (0 : Int)) ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((-10000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 10000)) ∧ ((Znth j values (0 : Int)) ≠ (0 : Int)))) ” &&
  “ (start = 3) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Z.rem n 2) = (Z.rem start 2)) ” &&
  “ ((Z.rem (i - start) 2) = (0 : Int)) ” &&
  “ (OutputPrefix ((@sublist Int) ((0 : Int)) (i) (values)) written (Z.quot (10000 * start) 3)) ”
  &&  (int64Array.undef_full (b + (i * sizeof(INT64))) 2)
  ** (intArray.full a n values)
  ** (int64Array.seg b (0 : Int) i written)
  ** (int64Array.undef_seg b (i + 2) n)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_llabs_safety_wit_1 : llabs_safety_wit_1 (programVariables := programVariables)
  proof_of_llabs_safety_wit_2 : llabs_safety_wit_2 (programVariables := programVariables)
  proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1 (programVariables := programVariables)
  proof_of_gcdll_safety_wit_2 : gcdll_safety_wit_2 (programVariables := programVariables)
  proof_of_gcdll_safety_wit_3 : gcdll_safety_wit_3 (programVariables := programVariables)
  proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1 (programVariables := programVariables)
  proof_of_pair_fill_safety_wit_1 : pair_fill_safety_wit_1 (programVariables := programVariables)
  proof_of_pair_fill_safety_wit_3 : pair_fill_safety_wit_3 (programVariables := programVariables)
  proof_of_pair_fill_safety_wit_5 : pair_fill_safety_wit_5 (programVariables := programVariables)
  proof_of_pair_fill_partial_solve_wit_1 : pair_fill_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pair_fill_partial_solve_wit_2 : pair_fill_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pair_fill_partial_solve_wit_3 : pair_fill_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pair_fill_partial_solve_wit_4 : pair_fill_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_pair_fill_partial_solve_wit_5 : pair_fill_partial_solve_wit_5 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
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
  proof_of_llabs_return_wit_1 : llabs_return_wit_1 (programVariables := programVariables)
  proof_of_llabs_return_wit_2 : llabs_return_wit_2 (programVariables := programVariables)
  proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2 (programVariables := programVariables)
  proof_of_gcdll_return_wit_1 : gcdll_return_wit_1 (programVariables := programVariables)
  proof_of_pair_fill_safety_wit_2 : pair_fill_safety_wit_2 (programVariables := programVariables)
  proof_of_pair_fill_safety_wit_4 : pair_fill_safety_wit_4 (programVariables := programVariables)
  proof_of_pair_fill_return_wit_1 : pair_fill_return_wit_1 (programVariables := programVariables)
  proof_of_pair_fill_partial_solve_wit_3_pure : pair_fill_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_goal
