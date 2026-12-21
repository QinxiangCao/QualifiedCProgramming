import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P063_1977C_nikita_and_lcm_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def gcdll_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((( &( "t" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
|--
  “ ((a_2 ≠ (-9223372036854775808)) ∨ (b_2 ≠ (-1))) ” &&
  “ (b_2 ≠ (0 : Int)) ”

noncomputable def gcdll_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000001)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) ,
  TT && emp 
|--
  “ (1 <= a) ” &&
  “ (a <= 1000000001) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ ((GcdValue (a) (b)) = (GcdValue (a) (b))) ”
  &&  emp

noncomputable def gcdll_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= b_2) ” &&
  “ (b_2 <= 1000000001) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ”
  &&  emp
)

noncomputable def gcdll_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b)))

noncomputable def gcdll_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((Z.rem a_2 b_2) <= 1000000000)

noncomputable def gcdll_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem a_2 b_2))

noncomputable def gcdll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
)

noncomputable def gcdll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  (a_2 = (GcdValue (a) (b)))

noncomputable def lcm_cap_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (1 <= cap)) (PreH2 : (cap <= 1000000000)) (PreH3 : (1 <= a)) (PreH4 : (a <= (cap + 1))) (PreH5 : (1 <= b)) (PreH6 : (b <= cap)) (PreH7 : (g = (GcdValue (a) (b)))) (PreH8 : (1 <= g)) (PreH9 : (g <= b)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ ((cap ≠ (-9223372036854775808)) ∨ (b ≠ (-1))) ” &&
  “ (b ≠ (0 : Int)) ”

noncomputable def lcm_cap_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (1 <= cap)) (PreH2 : (cap <= 1000000000)) (PreH3 : (1 <= a)) (PreH4 : (a <= (cap + 1))) (PreH5 : (1 <= b)) (PreH6 : (b <= cap)) (PreH7 : (g = (GcdValue (a) (b)))) (PreH8 : (1 <= g)) (PreH9 : (g <= b)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ ((a ≠ (-9223372036854775808)) ∨ (g ≠ (-1))) ” &&
  “ (g ≠ (0 : Int)) ”

noncomputable def lcm_cap_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) > (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ ((cap + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cap + 1)) ”

noncomputable def lcm_cap_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) > (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lcm_cap_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) <= (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ (((Z.quot a g) * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot a g) * b)) ”
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) <= (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ (((Z.quot a g) * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot a g) * b)) ”
)

noncomputable def lcm_cap_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) <= (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ (((Z.quot a g) * b) <= 9223372036854775807) ”

noncomputable def lcm_cap_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) <= (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ ((-9223372036854775808) <= ((Z.quot a g) * b)) ”

noncomputable def lcm_cap_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) <= (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ ((a ≠ (-9223372036854775808)) ∨ (g ≠ (-1))) ” &&
  “ (g ≠ (0 : Int)) ”

noncomputable def lcm_cap_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) > cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |-> (((Z.quot a g) * b)))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ ((cap + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cap + 1)) ”

noncomputable def lcm_cap_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) > cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |-> (((Z.quot a g) * b)))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lcm_cap_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (cap : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) ,
  TT && emp 
|--
  “ (1 <= cap) ” &&
  “ (cap <= 1000000000) ” &&
  “ (1 <= a) ” &&
  “ (a <= (cap + 1)) ” &&
  “ (1 <= b) ” &&
  “ (b <= cap) ” &&
  “ (retval = (GcdValue (a) (b))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= b) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) ,
  TT && emp 
|--
  “ (retval <= b) ” &&
  “ (1 <= retval) ”
  &&  emp
)

noncomputable def lcm_cap_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) ,
  (retval <= b)

noncomputable def lcm_cap_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) ,
  (1 <= retval)

noncomputable def lcm_cap_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) > cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (1 <= (cap + 1)) ” &&
  “ ((cap + 1) <= (cap + 1)) ” &&
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) > cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
)

noncomputable def lcm_cap_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) > cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  (LcmCapValue a b cap (cap + 1))

noncomputable def lcm_cap_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) <= cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (1 <= ((Z.quot a g) * b)) ” &&
  “ (((Z.quot a g) * b) <= (cap + 1)) ” &&
  “ (LcmCapValue a b cap ((Z.quot a g) * b)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) <= cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (LcmCapValue a b cap ((Z.quot a g) * b)) ” &&
  “ (1 <= ((Z.quot a g) * b)) ”
  &&  emp
)

noncomputable def lcm_cap_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) <= cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  (LcmCapValue a b cap ((Z.quot a g) * b))

noncomputable def lcm_cap_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) <= cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  (1 <= ((Z.quot a g) * b))

noncomputable def lcm_cap_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) > (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  TT && emp 
|--
  “ (1 <= (cap + 1)) ” &&
  “ ((cap + 1) <= (cap + 1)) ” &&
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) > (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  TT && emp 
|--
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
)

noncomputable def lcm_cap_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) > (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  (LcmCapValue a b cap (cap + 1))

noncomputable def lcm_cap_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (cap : Int) ,
forall (PreH1 : (1 <= cap)) (PreH2 : (cap <= 1000000000)) (PreH3 : (1 <= a)) (PreH4 : (a <= (cap + 1))) (PreH5 : (1 <= b)) (PreH6 : (b <= cap)) ,
  TT && emp 
|--
  “ (1 <= a) ” &&
  “ (a <= 1000000001) ” &&
  “ (1 <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= cap) ” &&
  “ (cap <= 1000000000) ” &&
  “ (1 <= a) ” &&
  “ (a <= (cap + 1)) ” &&
  “ (1 <= b) ” &&
  “ (b <= cap) ”
  &&  emp

noncomputable def cmp_int_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  ((( &( "b" ) )) # Int |-> (vy))
  ** ((( &( "a" ) )) # Int |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ ((1 - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - (0 : Int))) ”

noncomputable def cmp_int_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  ((( &( "b" ) )) # Int |-> (vy))
  ** ((( &( "a" ) )) # Int |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (((0 : Int) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - 1)) ”

noncomputable def cmp_int_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  ((( &( "b" ) )) # Int |-> (vy))
  ** ((( &( "a" ) )) # Int |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (((0 : Int) - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - (0 : Int))) ”

noncomputable def cmp_int_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx > vy)) ,
  ((( &( "b" ) )) # Int |-> (vy))
  ** ((( &( "a" ) )) # Int |-> (vx))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ False ”

noncomputable def cmp_int_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  emp
)

noncomputable def cmp_int_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  (CompareResult vx vy ((0 : Int) - (0 : Int)))

noncomputable def cmp_int_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  emp
)

noncomputable def cmp_int_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  (CompareResult vx vy ((0 : Int) - 1))

noncomputable def cmp_int_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  emp
)

noncomputable def cmp_int_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  (CompareResult vx vy (1 - (0 : Int)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "mx" ) )) # Int |->_)
  ** (intArray.undef_full retval n)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full input n original)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "all" ) )) # Int64 |->_)
  ** ((( &( "mx" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval n)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full input n original)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "all" ) )) # Int64 |-> (1))
  ** ((( &( "mx" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full retval n)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full input n original)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (intArray.full input n original)
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1))) (PreH3 : (LcmCapValue all (Znth i copied (0 : Int)) mx_2 retval_2)) (PreH4 : (i < n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all" ) )) # Int64 |-> (retval_2))
  ** (intArray.full input n original)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1))) (PreH3 : (LcmCapValue all (Znth i copied (0 : Int)) mx_2 retval_2)) (PreH4 : (i < n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all" ) )) # Int64 |-> (retval_2))
  ** (intArray.full input n original)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : (all = all)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH12 : (CopyMaxState original copied n all)) (PreH13 : (LcmPrefixState copied n all all)) (PreH14 : (Permutation copied sorted)) (PreH15 : (Permutation copied sorted)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (all = mx_2)) (PreH18 : (i >= n)) (PreH19 : (a_2 ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (((@Zlength Int) (copied)) = n)) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH26 : (1 <= mx_2)) (PreH27 : (mx_2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= all)) (PreH31 : (all <= (mx_2 + 1))) (PreH32 : (CopyMaxState original copied n mx_2)) (PreH33 : (LcmPrefixState copied i mx_2 all)) (PreH34 : (finished_i >= n)) (PreH35 : (a ≠ (0 : Int))) (PreH36 : (n = ((@Zlength Int) (original)))) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH40 : ((0 : Int) <= finished_i)) (PreH41 : (finished_i <= n)) (PreH42 : ((0 : Int) <= mx)) (PreH43 : (mx <= 1000000000)) (PreH44 : (CopyMaxState original copied finished_i mx)) (PreH45 : (retval ≠ (0 : Int))) (PreH46 : (original = input_values)) (PreH47 : (n = ((@Zlength Int) (original)))) (PreH48 : (1 <= n)) (PreH49 : (n <= 2000)) (PreH50 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (all))
  ** ((( &( "all" ) )) # Int64 |-> (all))
  ** (intArray.full input n original)
  ** (intArray.full a_2 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : (all = all)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH12 : (CopyMaxState original copied n all)) (PreH13 : (LcmPrefixState copied n all all)) (PreH14 : (Permutation copied sorted)) (PreH15 : (Permutation copied sorted)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (all = mx_2)) (PreH18 : (i >= n)) (PreH19 : (a_2 ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (((@Zlength Int) (copied)) = n)) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH26 : (1 <= mx_2)) (PreH27 : (mx_2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= all)) (PreH31 : (all <= (mx_2 + 1))) (PreH32 : (CopyMaxState original copied n mx_2)) (PreH33 : (LcmPrefixState copied i mx_2 all)) (PreH34 : (finished_i >= n)) (PreH35 : (a ≠ (0 : Int))) (PreH36 : (n = ((@Zlength Int) (original)))) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH40 : ((0 : Int) <= finished_i)) (PreH41 : (finished_i <= n)) (PreH42 : ((0 : Int) <= mx)) (PreH43 : (mx <= 1000000000)) (PreH44 : (CopyMaxState original copied finished_i mx)) (PreH45 : (retval ≠ (0 : Int))) (PreH46 : (original = input_values)) (PreH47 : (n = ((@Zlength Int) (original)))) (PreH48 : (1 <= n)) (PreH49 : (n <= 2000)) (PreH50 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "q" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (all))
  ** ((( &( "all" ) )) # Int64 |-> (all))
  ** (intArray.full input n original)
  ** (intArray.full a_2 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : (a_3 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= mx_3)) (PreH8 : (mx_3 <= 1000000000)) (PreH9 : (all_2 = mx_3)) (PreH10 : (1 <= q)) (PreH11 : (q <= 31624)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= n)) (PreH14 : (((q - 1) * (q - 1)) <= mx_3)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH17 : (CopyMaxState original copied n mx_3)) (PreH18 : (LcmPrefixState copied n mx_3 all_2)) (PreH19 : (Permutation copied sorted)) (PreH20 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH21 : (a_2 ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (((@Zlength Int) (copied)) = n)) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (1 <= n)) (PreH26 : (n <= 2000)) (PreH27 : (1 <= all)) (PreH28 : (all <= 1000000000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH31 : (CopyMaxState original copied n all)) (PreH32 : (LcmPrefixState copied n all all)) (PreH33 : (Permutation copied sorted)) (PreH34 : (Permutation copied sorted)) (PreH35 : (((@Zlength Int) (sorted)) = n)) (PreH36 : (all = mx_2)) (PreH37 : (i >= n)) (PreH38 : (a_2 ≠ (0 : Int))) (PreH39 : (n = ((@Zlength Int) (original)))) (PreH40 : (((@Zlength Int) (copied)) = n)) (PreH41 : (1 <= n)) (PreH42 : (n <= 2000)) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH45 : (1 <= mx_2)) (PreH46 : (mx_2 <= 1000000000)) (PreH47 : ((0 : Int) <= i)) (PreH48 : (i <= n)) (PreH49 : (1 <= all)) (PreH50 : (all <= (mx_2 + 1))) (PreH51 : (CopyMaxState original copied n mx_2)) (PreH52 : (LcmPrefixState copied i mx_2 all)) (PreH53 : (finished_i >= n)) (PreH54 : (a ≠ (0 : Int))) (PreH55 : (n = ((@Zlength Int) (original)))) (PreH56 : (1 <= n)) (PreH57 : (n <= 2000)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : ((0 : Int) <= finished_i)) (PreH60 : (finished_i <= n)) (PreH61 : ((0 : Int) <= mx)) (PreH62 : (mx <= 1000000000)) (PreH63 : (CopyMaxState original copied finished_i mx)) (PreH64 : (retval ≠ (0 : Int))) (PreH65 : (original = input_values)) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_3))
  ** ((( &( "mx" ) )) # Int |-> (mx_3))
  ** ((( &( "all" ) )) # Int64 |-> (all_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((q * q) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q * q)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) <= mx_3)) (PreH2 : (a_3 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1) * (q - 1)) <= mx_3)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3)) (PreH19 : (LcmPrefixState copied n mx_3 all_2)) (PreH20 : (Permutation copied sorted)) (PreH21 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH22 : (a_2 ≠ (0 : Int))) (PreH23 : (n = ((@Zlength Int) (original)))) (PreH24 : (((@Zlength Int) (copied)) = n)) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all)) (PreH33 : (LcmPrefixState copied n all all)) (PreH34 : (Permutation copied sorted)) (PreH35 : (Permutation copied sorted)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : ((0 : Int) <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1))) (PreH52 : (CopyMaxState original copied n mx_2)) (PreH53 : (LcmPrefixState copied i mx_2 all)) (PreH54 : (finished_i >= n)) (PreH55 : (a ≠ (0 : Int))) (PreH56 : (n = ((@Zlength Int) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH60 : ((0 : Int) <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : ((0 : Int) <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx)) (PreH65 : (retval ≠ (0 : Int))) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_3))
  ** ((( &( "mx" ) )) # Int |-> (mx_3))
  ** ((( &( "all" ) )) # Int64 |-> (all_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((mx_3 ≠ (INT_MIN)) ∨ (q ≠ (-1))) ” &&
  “ (q ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) <= mx_3)) (PreH2 : (a_3 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1) * (q - 1)) <= mx_3)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3)) (PreH19 : (LcmPrefixState copied n mx_3 all_2)) (PreH20 : (Permutation copied sorted)) (PreH21 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH22 : (a_2 ≠ (0 : Int))) (PreH23 : (n = ((@Zlength Int) (original)))) (PreH24 : (((@Zlength Int) (copied)) = n)) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all)) (PreH33 : (LcmPrefixState copied n all all)) (PreH34 : (Permutation copied sorted)) (PreH35 : (Permutation copied sorted)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : ((0 : Int) <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1))) (PreH52 : (CopyMaxState original copied n mx_2)) (PreH53 : (LcmPrefixState copied i mx_2 all)) (PreH54 : (finished_i >= n)) (PreH55 : (a ≠ (0 : Int))) (PreH56 : (n = ((@Zlength Int) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH60 : ((0 : Int) <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : ((0 : Int) <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx)) (PreH65 : (retval ≠ (0 : Int))) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_3))
  ** ((( &( "mx" ) )) # Int |-> (mx_3))
  ** ((( &( "all" ) )) # Int64 |-> (all_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) = (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_3))
  ** ((( &( "mx" ) )) # Int |-> (mx_3))
  ** ((( &( "all" ) )) # Int64 |-> (all_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((mx_3 ≠ (INT_MIN)) ∨ (q ≠ (-1))) ” &&
  “ (q ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) = (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "z" ) )) # Int |->_)
  ** (intArray.full ( &( "ds" ) ) 2 (q :: ((Z.quot mx_3 q) :: (@List.nil Int))))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_3))
  ** ((( &( "mx" ) )) # Int |-> (mx_3))
  ** ((( &( "all" ) )) # Int64 |-> (all_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (a_4 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= mx_4)) (PreH8 : (mx_4 <= 1000000000)) (PreH9 : (all_3 = mx_4)) (PreH10 : (1 <= q_2)) (PreH11 : (q_2 <= 31623)) (PreH12 : ((q_2 * q_2) <= mx_4)) (PreH13 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH14 : ((0 : Int) <= z)) (PreH15 : (z <= 2)) (PreH16 : ((0 : Int) <= ans_2)) (PreH17 : (ans_2 <= n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH20 : (CopyMaxState original copied n mx_4)) (PreH21 : (LcmPrefixState copied n mx_4 all_3)) (PreH22 : (Permutation copied sorted)) (PreH23 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH24 : ((Z.rem mx_3 q) = (0 : Int))) (PreH25 : ((q * q) <= mx_3)) (PreH26 : (a_3 ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (original)))) (PreH28 : (((@Zlength Int) (copied)) = n)) (PreH29 : (((@Zlength Int) (sorted)) = n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 2000)) (PreH32 : (1 <= mx_3)) (PreH33 : (mx_3 <= 1000000000)) (PreH34 : (all_2 = mx_3)) (PreH35 : (1 <= q)) (PreH36 : (q <= 31624)) (PreH37 : ((0 : Int) <= ans)) (PreH38 : (ans <= n)) (PreH39 : (((q - 1) * (q - 1)) <= mx_3)) (PreH40 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH42 : (CopyMaxState original copied n mx_3)) (PreH43 : (LcmPrefixState copied n mx_3 all_2)) (PreH44 : (Permutation copied sorted)) (PreH45 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH46 : (a_2 ≠ (0 : Int))) (PreH47 : (n = ((@Zlength Int) (original)))) (PreH48 : (((@Zlength Int) (copied)) = n)) (PreH49 : (((@Zlength Int) (sorted)) = n)) (PreH50 : (1 <= n)) (PreH51 : (n <= 2000)) (PreH52 : (1 <= all)) (PreH53 : (all <= 1000000000)) (PreH54 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH56 : (CopyMaxState original copied n all)) (PreH57 : (LcmPrefixState copied n all all)) (PreH58 : (Permutation copied sorted)) (PreH59 : (Permutation copied sorted)) (PreH60 : (((@Zlength Int) (sorted)) = n)) (PreH61 : (all = mx_2)) (PreH62 : (i >= n)) (PreH63 : (a_2 ≠ (0 : Int))) (PreH64 : (n = ((@Zlength Int) (original)))) (PreH65 : (((@Zlength Int) (copied)) = n)) (PreH66 : (1 <= n)) (PreH67 : (n <= 2000)) (PreH68 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH70 : (1 <= mx_2)) (PreH71 : (mx_2 <= 1000000000)) (PreH72 : ((0 : Int) <= i)) (PreH73 : (i <= n)) (PreH74 : (1 <= all)) (PreH75 : (all <= (mx_2 + 1))) (PreH76 : (CopyMaxState original copied n mx_2)) (PreH77 : (LcmPrefixState copied i mx_2 all)) (PreH78 : (finished_i >= n)) (PreH79 : (a ≠ (0 : Int))) (PreH80 : (n = ((@Zlength Int) (original)))) (PreH81 : (1 <= n)) (PreH82 : (n <= 2000)) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH84 : ((0 : Int) <= finished_i)) (PreH85 : (finished_i <= n)) (PreH86 : ((0 : Int) <= mx)) (PreH87 : (mx <= 1000000000)) (PreH88 : (CopyMaxState original copied finished_i mx)) (PreH89 : (retval ≠ (0 : Int))) (PreH90 : (original = input_values)) (PreH91 : (n = ((@Zlength Int) (original)))) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_4))
  ** ((( &( "mx" ) )) # Int |-> (mx_4))
  ** ((( &( "all" ) )) # Int64 |-> (all_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "ans" ) )) # Int |-> (ans_2))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "present" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Int |-> ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_4))
  ** ((( &( "mx" ) )) # Int |-> (mx_4))
  ** ((( &( "all" ) )) # Int64 |-> (all_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "ans" ) )) # Int |-> (ans_2))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "present" ) )) # Int |->_)
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Int |-> ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_4))
  ** ((( &( "mx" ) )) # Int |-> (mx_4))
  ** ((( &( "all" ) )) # Int64 |-> (all_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "ans" ) )) # Int |-> (ans_2))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "l" ) )) # Int64 |->_)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "present" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Int |-> ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_4))
  ** ((( &( "mx" ) )) # Int |-> (mx_4))
  ** ((( &( "all" ) )) # Int64 |-> (all_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "ans" ) )) # Int |-> (ans_2))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int64 |-> (1))
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "present" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Int |-> ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_4))
  ** ((( &( "mx" ) )) # Int |-> (mx_4))
  ** ((( &( "all" ) )) # Int64 |-> (all_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "ans" ) )) # Int |-> (ans_2))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((d ≠ (INT_MIN)) ∨ ((Znth i_2 sorted (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth i_2 sorted (0 : Int)) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((d ≠ (INT_MIN)) ∨ ((Znth i_2 sorted (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth i_2 sorted (0 : Int)) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (retval_2))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((i_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + 1)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (retval_2))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (retval_2))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((i_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + 1)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (retval_2))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((i_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((i_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + 1)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (count))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((z_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z_2 + 1)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (count))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l ≠ d)) (PreH2 : (present = (0 : Int))) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((z_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z_2 + 1)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l ≠ d)) (PreH2 : (present = (0 : Int))) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (present ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((z_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z_2 + 1)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (present ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((z_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z_2 + 1)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_4))
  ** ((( &( "mx" ) )) # Int |-> (mx_4))
  ** ((( &( "all" ) )) # Int64 |-> (all_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_2))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((q_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q_2 + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_4))
  ** ((( &( "mx" ) )) # Int |-> (mx_4))
  ** ((( &( "all" ) )) # Int64 |-> (all_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "ans" ) )) # Int |-> (ans_2))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_3))
  ** ((( &( "mx" ) )) # Int |-> (mx_3))
  ** ((( &( "all" ) )) # Int64 |-> (all_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_3))
  ** ((( &( "mx" ) )) # Int |-> (mx_3))
  ** ((( &( "all" ) )) # Int64 |-> (all_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (input_values)))) (PreH2 : (((@Zlength Int) (input_values)) <= 2000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> ((1 <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) ,
  (intArray.full input n input_values)
|--
  EX original : (List Int),
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.undef_full retval n)
  ** (intArray.full input n original)
|--
  EX copied : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (CopyMaxState original copied (0 : Int) (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.seg retval (0 : Int) (0 : Int) copied)
  ** (intArray.undef_seg retval (0 : Int) n)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CopyMaxState input_values (@List.nil Int) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (CopyMaxState input_values (@List.nil Int) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
|--
  EX copied_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000000000) ” &&
  “ (CopyMaxState original copied_2 (i + 1) (Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.seg a (0 : Int) (i + 1) copied_2)
  ** (intArray.undef_seg a (i + 1) n)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CopyMaxState input_values (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (i + 1) (Znth (i - (0 : Int)) (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000000000) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (CopyMaxState input_values (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (i + 1) (Znth (i - (0 : Int)) (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (0 : Int)))

noncomputable def solver_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((Znth (i - (0 : Int)) (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000000000)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
|--
  EX copied_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied_2 (i + 1) mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.seg a (0 : Int) (i + 1) copied_2)
  ** (intArray.undef_seg a (i + 1) n)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CopyMaxState input_values (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (i + 1) mx) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (CopyMaxState input_values (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (i + 1) mx)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a n copied)
  ** (intArray.full input n original)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (mx + 1)) ” &&
  “ (CopyMaxState original copied n mx) ” &&
  “ (LcmPrefixState copied (0 : Int) mx 1) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a n copied)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (LcmPrefixState copied (0 : Int) mx 1) ” &&
  “ (CopyMaxState input_values copied n mx) ” &&
  “ (1 <= mx) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (copied)) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (LcmPrefixState copied (0 : Int) mx 1)

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (CopyMaxState input_values copied n mx)

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (1 <= mx)

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))

noncomputable def solver_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (((@Zlength Int) (copied)) = n)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1))) (PreH3 : (LcmCapValue all (Znth i copied (0 : Int)) mx_2 retval_2)) (PreH4 : (i < n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** (intArray.full input n original)
|--
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied (i + 1) mx_2 retval_2) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1))) (PreH3 : (LcmCapValue all (Znth i copied (0 : Int)) mx_2 retval_2)) (PreH4 : (i < n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (LcmPrefixState copied (i + 1) mx_2 retval_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1))) (PreH3 : (LcmCapValue all (Znth i copied (0 : Int)) mx_2 retval_2)) (PreH4 : (i < n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (LcmPrefixState copied (i + 1) mx_2 retval_2)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all ≠ mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1))) (PreH16 : (CopyMaxState original copied n mx_2)) (PreH17 : (LcmPrefixState copied i mx_2 all)) (PreH18 : (finished_i >= n)) (PreH19 : (a ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : ((0 : Int) <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx)) (PreH29 : (retval ≠ (0 : Int))) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
|--
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ (all ≠ mx_2) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied n mx_2 all) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original n) ” &&
  “ (all ≠ mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all ≠ mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1))) (PreH16 : (CopyMaxState original copied n mx_2)) (PreH17 : (LcmPrefixState copied i mx_2 all)) (PreH18 : (finished_i >= n)) (PreH19 : (a ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : ((0 : Int) <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx)) (PreH29 : (retval ≠ (0 : Int))) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values n) ” &&
  “ (LcmPrefixState copied n mx_2 all) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all ≠ mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1))) (PreH16 : (CopyMaxState original copied n mx_2)) (PreH17 : (LcmPrefixState copied i mx_2 all)) (PreH18 : (finished_i >= n)) (PreH19 : (a ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : ((0 : Int) <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx)) (PreH29 : (retval ≠ (0 : Int))) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values n)

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all ≠ mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1))) (PreH16 : (CopyMaxState original copied n mx_2)) (PreH17 : (LcmPrefixState copied i mx_2 all)) (PreH18 : (finished_i >= n)) (PreH19 : (a ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : ((0 : Int) <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx)) (PreH29 : (retval ≠ (0 : Int))) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (LcmPrefixState copied n mx_2 all)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (Permutation copied sorted)) (PreH2 : (((@Zlength Int) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_2 n sorted)
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** (intArray.full input n original) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ (all = all) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "mx" ) )) # Int |-> (all))
  ** (intArray.full input n original)
  ** (intArray.full a_2 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (Permutation copied sorted)) (PreH2 : (((@Zlength Int) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (LcmPrefixState copied n mx_2 mx_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (Permutation copied sorted)) (PreH2 : (((@Zlength Int) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (LcmPrefixState copied n mx_2 mx_2)

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (Permutation copied sorted)) (PreH2 : (((@Zlength Int) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : (all = all)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH12 : (CopyMaxState original copied n all)) (PreH13 : (LcmPrefixState copied n all all)) (PreH14 : (Permutation copied sorted)) (PreH15 : (Permutation copied sorted)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (all = mx_2)) (PreH18 : (i >= n)) (PreH19 : (a_2 ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (((@Zlength Int) (copied)) = n)) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH26 : (1 <= mx_2)) (PreH27 : (mx_2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= all)) (PreH31 : (all <= (mx_2 + 1))) (PreH32 : (CopyMaxState original copied n mx_2)) (PreH33 : (LcmPrefixState copied i mx_2 all)) (PreH34 : (finished_i >= n)) (PreH35 : (a ≠ (0 : Int))) (PreH36 : (n = ((@Zlength Int) (original)))) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH40 : ((0 : Int) <= finished_i)) (PreH41 : (finished_i <= n)) (PreH42 : ((0 : Int) <= mx)) (PreH43 : (mx <= 1000000000)) (PreH44 : (CopyMaxState original copied finished_i mx)) (PreH45 : (retval ≠ (0 : Int))) (PreH46 : (original = input_values)) (PreH47 : (n = ((@Zlength Int) (original)))) (PreH48 : (1 <= n)) (PreH49 : (n <= 2000)) (PreH50 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_2 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ (all = all) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 31624) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((1 - 1) * (1 - 1)) <= all) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original all 1 (0 : Int) (0 : Int)) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_2 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH11 : (CopyMaxState original copied n all)) (PreH12 : (LcmPrefixState copied n all all)) (PreH13 : (Permutation copied sorted)) (PreH14 : (Permutation copied sorted)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (all = mx_2)) (PreH17 : (i >= n)) (PreH18 : (a_2 ≠ (0 : Int))) (PreH19 : (n = ((@Zlength Int) (original)))) (PreH20 : (((@Zlength Int) (copied)) = n)) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH25 : (1 <= mx_2)) (PreH26 : (mx_2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (1 <= all)) (PreH30 : (all <= (mx_2 + 1))) (PreH31 : (CopyMaxState original copied n mx_2)) (PreH32 : (LcmPrefixState copied i mx_2 all)) (PreH33 : (finished_i >= n)) (PreH34 : (a ≠ (0 : Int))) (PreH35 : (n = ((@Zlength Int) (original)))) (PreH36 : (1 <= n)) (PreH37 : (n <= 2000)) (PreH38 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH39 : ((0 : Int) <= finished_i)) (PreH40 : (finished_i <= n)) (PreH41 : ((0 : Int) <= mx)) (PreH42 : (mx <= 1000000000)) (PreH43 : (CopyMaxState original copied finished_i mx)) (PreH44 : (retval ≠ (0 : Int))) (PreH45 : (original = input_values)) (PreH46 : (n = ((@Zlength Int) (original)))) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorBestState input_values mx_2 1 (0 : Int) (0 : Int)) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH11 : (CopyMaxState original copied n all)) (PreH12 : (LcmPrefixState copied n all all)) (PreH13 : (Permutation copied sorted)) (PreH14 : (Permutation copied sorted)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (all = mx_2)) (PreH17 : (i >= n)) (PreH18 : (a_2 ≠ (0 : Int))) (PreH19 : (n = ((@Zlength Int) (original)))) (PreH20 : (((@Zlength Int) (copied)) = n)) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH25 : (1 <= mx_2)) (PreH26 : (mx_2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (1 <= all)) (PreH30 : (all <= (mx_2 + 1))) (PreH31 : (CopyMaxState original copied n mx_2)) (PreH32 : (LcmPrefixState copied i mx_2 all)) (PreH33 : (finished_i >= n)) (PreH34 : (a ≠ (0 : Int))) (PreH35 : (n = ((@Zlength Int) (original)))) (PreH36 : (1 <= n)) (PreH37 : (n <= 2000)) (PreH38 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH39 : ((0 : Int) <= finished_i)) (PreH40 : (finished_i <= n)) (PreH41 : ((0 : Int) <= mx)) (PreH42 : (mx <= 1000000000)) (PreH43 : (CopyMaxState original copied finished_i mx)) (PreH44 : (retval ≠ (0 : Int))) (PreH45 : (original = input_values)) (PreH46 : (n = ((@Zlength Int) (original)))) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorBestState input_values mx_2 1 (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) = (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full ( &( "ds" ) ) 2 (q :: ((Z.quot mx_3 q) :: (@List.nil Int))))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31623) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_3 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q :: ((Z.quot mx_3 q) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < 2) ” &&
  “ ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) = (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) <= mx_4) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ (DivisorScanState sorted (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) (0 : Int) (0 : Int) (0 : Int) 1) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_4 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorScanState sorted (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) (0 : Int) (0 : Int) (0 : Int) 1) ” &&
  “ (1 <= ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) + 1)) ” &&
  “ ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) <= mx_4) ” &&
  “ (1 <= (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorScanState sorted (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) (0 : Int) (0 : Int) (0 : Int) 1)

noncomputable def solver_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (1 <= ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) + 1))

noncomputable def solver_entail_wit_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) <= mx_4)

noncomputable def solver_entail_wit_10_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (1 <= (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)))

noncomputable def solver_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= (i_2 + 1)) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) 1 (count + 1) retval_2) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorScanState sorted d (i_2 + 1) 1 (count + 1) retval_2) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_11_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorScanState sorted d (i_2 + 1) 1 (count + 1) retval_2)

noncomputable def solver_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= (i_2 + 1)) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) present (count + 1) retval_2) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorScanState sorted d (i_2 + 1) present (count + 1) retval_2) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_3 : Int) =>
  (“ (CompareResult vx vy retval_3) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_11_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorScanState sorted d (i_2 + 1) present (count + 1) retval_2)

noncomputable def solver_entail_wit_11_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (i_2 + 1)) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) 1 count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorScanState sorted d (i_2 + 1) 1 count l) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_11_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorScanState sorted d (i_2 + 1) 1 count l)

noncomputable def solver_entail_wit_11_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (i_2 + 1)) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorScanState sorted d (i_2 + 1) present count l) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_11_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorScanState sorted d (i_2 + 1) present count l)

noncomputable def solver_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) count) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) count) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1) count)

noncomputable def solver_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l ≠ d)) (PreH2 : (present = (0 : Int))) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) ans_3) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l ≠ d)) (PreH2 : (present = (0 : Int))) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l ≠ d)) (PreH2 : (present = (0 : Int))) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3)

noncomputable def solver_entail_wit_12_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (present ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) ans_3) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (present ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_12_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (present ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3)

noncomputable def solver_entail_wit_12_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) ans_3) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_12_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) > mx_3)) (PreH2 : (a_3 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1) * (q - 1)) <= mx_3)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3)) (PreH19 : (LcmPrefixState copied n mx_3 all_2)) (PreH20 : (Permutation copied sorted)) (PreH21 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH22 : (a_2 ≠ (0 : Int))) (PreH23 : (n = ((@Zlength Int) (original)))) (PreH24 : (((@Zlength Int) (copied)) = n)) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all)) (PreH33 : (LcmPrefixState copied n all all)) (PreH34 : (Permutation copied sorted)) (PreH35 : (Permutation copied sorted)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : ((0 : Int) <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1))) (PreH52 : (CopyMaxState original copied n mx_2)) (PreH53 : (LcmPrefixState copied i mx_2 all)) (PreH54 : (finished_i >= n)) (PreH55 : (a ≠ (0 : Int))) (PreH56 : (n = ((@Zlength Int) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH60 : ((0 : Int) <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : ((0 : Int) <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx)) (PreH65 : (retval ≠ (0 : Int))) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  ((( &( "mx" ) )) # Int |-> (mx_3))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all_2) ” &&
  “ (all_2 <= 1000000000) ” &&
  “ (all_2 = all_2) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original ans) ” &&
  “ ((q * q) > mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "mx" ) )) # Int |-> (all_2))
  ** (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) > mx_3)) (PreH2 : (a_3 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1) * (q - 1)) <= mx_3)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3)) (PreH19 : (LcmPrefixState copied n mx_3 all_2)) (PreH20 : (Permutation copied sorted)) (PreH21 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH22 : (a_2 ≠ (0 : Int))) (PreH23 : (n = ((@Zlength Int) (original)))) (PreH24 : (((@Zlength Int) (copied)) = n)) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all)) (PreH33 : (LcmPrefixState copied n all all)) (PreH34 : (Permutation copied sorted)) (PreH35 : (Permutation copied sorted)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : ((0 : Int) <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1))) (PreH52 : (CopyMaxState original copied n mx_2)) (PreH53 : (LcmPrefixState copied i mx_2 all)) (PreH54 : (finished_i >= n)) (PreH55 : (a ≠ (0 : Int))) (PreH56 : (n = ((@Zlength Int) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH60 : ((0 : Int) <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : ((0 : Int) <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx)) (PreH65 : (retval ≠ (0 : Int))) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values ans) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) > mx_3)) (PreH2 : (a_3 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1) * (q - 1)) <= mx_3)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3)) (PreH19 : (LcmPrefixState copied n mx_3 all_2)) (PreH20 : (Permutation copied sorted)) (PreH21 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH22 : (a_2 ≠ (0 : Int))) (PreH23 : (n = ((@Zlength Int) (original)))) (PreH24 : (((@Zlength Int) (copied)) = n)) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all)) (PreH33 : (LcmPrefixState copied n all all)) (PreH34 : (Permutation copied sorted)) (PreH35 : (Permutation copied sorted)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : ((0 : Int) <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1))) (PreH52 : (CopyMaxState original copied n mx_2)) (PreH53 : (LcmPrefixState copied i mx_2 all)) (PreH54 : (finished_i >= n)) (PreH55 : (a ≠ (0 : Int))) (PreH56 : (n = ((@Zlength Int) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH60 : ((0 : Int) <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : ((0 : Int) <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx)) (PreH65 : (retval ≠ (0 : Int))) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values ans)

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= (q_2 + 1)) ” &&
  “ ((q_2 + 1) <= 31624) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ ((((q_2 + 1) - 1) * ((q_2 + 1) - 1)) <= mx_4) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 (q_2 + 1) (0 : Int) ans_2) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorBestState input_values mx_4 (q_2 + 1) (0 : Int) ans_2) ” &&
  “ ((((q_2 + 1) - 1) * ((q_2 + 1) - 1)) <= mx_4) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_14_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorBestState input_values mx_4 (q_2 + 1) (0 : Int) ans_2)

noncomputable def solver_entail_wit_14_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((((q_2 + 1) - 1) * ((q_2 + 1) - 1)) <= mx_4)

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ((((q + 1) - 1) * ((q + 1) - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 (q + 1) (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (DivisorBestState input_values mx_3 (q + 1) (0 : Int) ans) ” &&
  “ ((((q + 1) - 1) * ((q + 1) - 1)) <= mx_3) ”
  &&  emp &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
)

noncomputable def solver_entail_wit_14_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (DivisorBestState input_values mx_3 (q + 1) (0 : Int) ans)

noncomputable def solver_entail_wit_14_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((((q + 1) - 1) * ((q + 1) - 1)) <= mx_3)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : (a_3 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= all_2)) (PreH7 : (all_2 <= 1000000000)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= n)) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original ans)) (PreH11 : ((q * q) > mx_3)) (PreH12 : (a_3 ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (original)))) (PreH14 : (((@Zlength Int) (copied)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : (1 <= mx_3)) (PreH19 : (mx_3 <= 1000000000)) (PreH20 : (all_2 = mx_3)) (PreH21 : (1 <= q)) (PreH22 : (q <= 31624)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= n)) (PreH25 : (((q - 1) * (q - 1)) <= mx_3)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH28 : (CopyMaxState original copied n mx_3)) (PreH29 : (LcmPrefixState copied n mx_3 all_2)) (PreH30 : (Permutation copied sorted)) (PreH31 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH32 : (a_2 ≠ (0 : Int))) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (((@Zlength Int) (copied)) = n)) (PreH35 : (((@Zlength Int) (sorted)) = n)) (PreH36 : (1 <= n)) (PreH37 : (n <= 2000)) (PreH38 : (1 <= all)) (PreH39 : (all <= 1000000000)) (PreH40 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH42 : (CopyMaxState original copied n all)) (PreH43 : (LcmPrefixState copied n all all)) (PreH44 : (Permutation copied sorted)) (PreH45 : (Permutation copied sorted)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (all = mx_2)) (PreH48 : (i >= n)) (PreH49 : (a_2 ≠ (0 : Int))) (PreH50 : (n = ((@Zlength Int) (original)))) (PreH51 : (((@Zlength Int) (copied)) = n)) (PreH52 : (1 <= n)) (PreH53 : (n <= 2000)) (PreH54 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH56 : (1 <= mx_2)) (PreH57 : (mx_2 <= 1000000000)) (PreH58 : ((0 : Int) <= i)) (PreH59 : (i <= n)) (PreH60 : (1 <= all)) (PreH61 : (all <= (mx_2 + 1))) (PreH62 : (CopyMaxState original copied n mx_2)) (PreH63 : (LcmPrefixState copied i mx_2 all)) (PreH64 : (finished_i >= n)) (PreH65 : (a ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : ((0 : Int) <= finished_i)) (PreH71 : (finished_i <= n)) (PreH72 : ((0 : Int) <= mx)) (PreH73 : (mx <= 1000000000)) (PreH74 : (CopyMaxState original copied finished_i mx)) (PreH75 : (retval ≠ (0 : Int))) (PreH76 : (original = input_values)) (PreH77 : (n = ((@Zlength Int) (original)))) (PreH78 : (1 <= n)) (PreH79 : (n <= 2000)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values ans) ”
  &&  (intArray.full input n input_values)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= mx_2)) (PreH7 : (mx_2 <= 1000000000)) (PreH8 : (all ≠ mx_2)) (PreH9 : (CopyMaxState original copied n mx_2)) (PreH10 : (LcmPrefixState copied n mx_2 all)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original n)) (PreH12 : (all ≠ mx_2)) (PreH13 : (i >= n)) (PreH14 : (a_2 ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (((@Zlength Int) (copied)) = n)) (PreH17 : (1 <= n)) (PreH18 : (n <= 2000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH21 : (1 <= mx_2)) (PreH22 : (mx_2 <= 1000000000)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (1 <= all)) (PreH26 : (all <= (mx_2 + 1))) (PreH27 : (CopyMaxState original copied n mx_2)) (PreH28 : (LcmPrefixState copied i mx_2 all)) (PreH29 : (finished_i >= n)) (PreH30 : (a ≠ (0 : Int))) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= finished_i)) (PreH36 : (finished_i <= n)) (PreH37 : ((0 : Int) <= mx)) (PreH38 : (mx <= 1000000000)) (PreH39 : (CopyMaxState original copied finished_i mx)) (PreH40 : (retval ≠ (0 : Int))) (PreH41 : (original = input_values)) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values n) ”
  &&  (intArray.full input n input_values)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) ,
forall (PreH1 : (original = input_values)) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT)) = (n * sizeof(INT))) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.seg a (0 : Int) i copied)
  ** (intArray.undef_seg a i n)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((input + (i * sizeof(INT)))) # Int |-> ((Znth i original (0 : Int))))
  ** (intArray.missing_i input i (0 : Int) n original)
  ** (intArray.seg a (0 : Int) i copied)
  ** (intArray.undef_seg a i n)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.seg a (0 : Int) i copied)
  ** (intArray.undef_seg a i n)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
  ** (intArray.seg a (0 : Int) i copied)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
|--
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
|--
  “ ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx) ” &&
  “ (i < n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)

noncomputable def solver_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (intArray.full input n original)
  ** (intArray.seg a (0 : Int) finished_i copied)
  ** (intArray.undef_seg a finished_i n)
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ (((@Zlength Int) (copied)) = finished_i) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (1 >= (-9223372036854775808))) (PreH3 : (mx <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (mx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (finished_i >= n)) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (original)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 2000)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= finished_i)) (PreH14 : (finished_i <= n)) (PreH15 : ((0 : Int) <= mx)) (PreH16 : (mx <= 1000000000)) (PreH17 : (CopyMaxState original copied finished_i mx)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (original = input_values)) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (intArray.full input n original)
  ** (intArray.seg a (0 : Int) finished_i copied)
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ (((@Zlength Int) (copied)) = finished_i) ”
)

noncomputable def solver_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (1 >= (-9223372036854775808))) (PreH3 : (mx <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (mx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (finished_i >= n)) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (original)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 2000)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= finished_i)) (PreH14 : (finished_i <= n)) (PreH15 : ((0 : Int) <= mx)) (PreH16 : (mx <= 1000000000)) (PreH17 : (CopyMaxState original copied finished_i mx)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (original = input_values)) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (intArray.full input n original)
  ** (intArray.seg a (0 : Int) finished_i copied)
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ (((@Zlength Int) (copied)) = finished_i) ”

noncomputable def solver_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.seg a (0 : Int) finished_i copied)
  ** (intArray.undef_seg a finished_i n)
|--
  “ (finished_i = n) ” &&
  “ (((@Zlength Int) (copied)) = finished_i) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.seg a (0 : Int) finished_i copied)
  ** (intArray.full input n original)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_6_pure (programVariables := programVariables) -> solver_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a_2 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= mx_2)) (PreH10 : (mx_2 <= 1000000000)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= all)) (PreH14 : (all <= (mx_2 + 1))) (PreH15 : (CopyMaxState original copied n mx_2)) (PreH16 : (LcmPrefixState copied i mx_2 all)) (PreH17 : (finished_i >= n)) (PreH18 : (a ≠ (0 : Int))) (PreH19 : (n = ((@Zlength Int) (original)))) (PreH20 : (1 <= n)) (PreH21 : (n <= 2000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= finished_i)) (PreH24 : (finished_i <= n)) (PreH25 : ((0 : Int) <= mx)) (PreH26 : (mx <= 1000000000)) (PreH27 : (CopyMaxState original copied finished_i mx)) (PreH28 : (retval ≠ (0 : Int))) (PreH29 : (original = input_values)) (PreH30 : (n = ((@Zlength Int) (original)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
|--
  “ (i < n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a_2 + (i * sizeof(INT)))) # Int |-> ((Znth i copied (0 : Int))))
  ** (intArray.missing_i a_2 i (0 : Int) n copied)
  ** (intArray.full input n original)

noncomputable def solver_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a_2 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= mx_2)) (PreH10 : (mx_2 <= 1000000000)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= all)) (PreH14 : (all <= (mx_2 + 1))) (PreH15 : (CopyMaxState original copied n mx_2)) (PreH16 : (LcmPrefixState copied i mx_2 all)) (PreH17 : (finished_i >= n)) (PreH18 : (a ≠ (0 : Int))) (PreH19 : (n = ((@Zlength Int) (original)))) (PreH20 : (1 <= n)) (PreH21 : (n <= 2000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= finished_i)) (PreH24 : (finished_i <= n)) (PreH25 : ((0 : Int) <= mx)) (PreH26 : (mx <= 1000000000)) (PreH27 : (CopyMaxState original copied finished_i mx)) (PreH28 : (retval ≠ (0 : Int))) (PreH29 : (original = input_values)) (PreH30 : (n = ((@Zlength Int) (original)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all" ) )) # Int64 |-> (all))
  ** (intArray.full input n original)
|--
  “ ((Znth i copied (0 : Int)) <= mx_2) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all <= 9223372036854775807)) (PreH2 : (all >= (-9223372036854775808))) (PreH3 : (i <= INT_MAX)) (PreH4 : (mx_2 <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (mx_2 >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a_2 ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (original)))) (PreH12 : (((@Zlength Int) (copied)) = n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 2000)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH17 : (1 <= mx_2)) (PreH18 : (mx_2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (1 <= all)) (PreH22 : (all <= (mx_2 + 1))) (PreH23 : (CopyMaxState original copied n mx_2)) (PreH24 : (LcmPrefixState copied i mx_2 all)) (PreH25 : (finished_i >= n)) (PreH26 : (a ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (original)))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : ((0 : Int) <= finished_i)) (PreH32 : (finished_i <= n)) (PreH33 : ((0 : Int) <= mx)) (PreH34 : (mx <= 1000000000)) (PreH35 : (CopyMaxState original copied finished_i mx)) (PreH36 : (retval ≠ (0 : Int))) (PreH37 : (original = input_values)) (PreH38 : (n = ((@Zlength Int) (original)))) (PreH39 : (1 <= n)) (PreH40 : (n <= 2000)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all" ) )) # Int64 |-> (all))
  ** (intArray.full input n original)
|--
  “ ((Znth i copied (0 : Int)) <= mx_2) ”
)

noncomputable def solver_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all <= 9223372036854775807)) (PreH2 : (all >= (-9223372036854775808))) (PreH3 : (i <= INT_MAX)) (PreH4 : (mx_2 <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (mx_2 >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a_2 ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (original)))) (PreH12 : (((@Zlength Int) (copied)) = n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 2000)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH17 : (1 <= mx_2)) (PreH18 : (mx_2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (1 <= all)) (PreH22 : (all <= (mx_2 + 1))) (PreH23 : (CopyMaxState original copied n mx_2)) (PreH24 : (LcmPrefixState copied i mx_2 all)) (PreH25 : (finished_i >= n)) (PreH26 : (a ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (original)))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : ((0 : Int) <= finished_i)) (PreH32 : (finished_i <= n)) (PreH33 : ((0 : Int) <= mx)) (PreH34 : (mx <= 1000000000)) (PreH35 : (CopyMaxState original copied finished_i mx)) (PreH36 : (retval ≠ (0 : Int))) (PreH37 : (original = input_values)) (PreH38 : (n = ((@Zlength Int) (original)))) (PreH39 : (1 <= n)) (PreH40 : (n <= 2000)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all" ) )) # Int64 |-> (all))
  ** (intArray.full input n original)
|--
  “ ((Znth i copied (0 : Int)) <= mx_2) ”

noncomputable def solver_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a_2 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= mx_2)) (PreH10 : (mx_2 <= 1000000000)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= all)) (PreH14 : (all <= (mx_2 + 1))) (PreH15 : (CopyMaxState original copied n mx_2)) (PreH16 : (LcmPrefixState copied i mx_2 all)) (PreH17 : (finished_i >= n)) (PreH18 : (a ≠ (0 : Int))) (PreH19 : (n = ((@Zlength Int) (original)))) (PreH20 : (1 <= n)) (PreH21 : (n <= 2000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= finished_i)) (PreH24 : (finished_i <= n)) (PreH25 : ((0 : Int) <= mx)) (PreH26 : (mx <= 1000000000)) (PreH27 : (CopyMaxState original copied finished_i mx)) (PreH28 : (retval ≠ (0 : Int))) (PreH29 : (original = input_values)) (PreH30 : (n = ((@Zlength Int) (original)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** (intArray.full input n original)
|--
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (1 <= (Znth i copied (0 : Int))) ” &&
  “ ((Znth i copied (0 : Int)) <= mx_2) ” &&
  “ (i < n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_2 n copied)
  ** (intArray.full input n original)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_8_pure (programVariables := programVariables) -> solver_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= mx_2)) (PreH7 : (mx_2 <= 1000000000)) (PreH8 : (all ≠ mx_2)) (PreH9 : (CopyMaxState original copied n mx_2)) (PreH10 : (LcmPrefixState copied n mx_2 all)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original n)) (PreH12 : (all ≠ mx_2)) (PreH13 : (i >= n)) (PreH14 : (a_2 ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (((@Zlength Int) (copied)) = n)) (PreH17 : (1 <= n)) (PreH18 : (n <= 2000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH21 : (1 <= mx_2)) (PreH22 : (mx_2 <= 1000000000)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (1 <= all)) (PreH26 : (all <= (mx_2 + 1))) (PreH27 : (CopyMaxState original copied n mx_2)) (PreH28 : (LcmPrefixState copied i mx_2 all)) (PreH29 : (finished_i >= n)) (PreH30 : (a ≠ (0 : Int))) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= finished_i)) (PreH36 : (finished_i <= n)) (PreH37 : ((0 : Int) <= mx)) (PreH38 : (mx <= 1000000000)) (PreH39 : (CopyMaxState original copied finished_i mx)) (PreH40 : (retval ≠ (0 : Int))) (PreH41 : (original = input_values)) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
|--
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ (all ≠ mx_2) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied n mx_2 all) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original n) ” &&
  “ (all ≠ mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_2 ((@Zlength Int) (input_values)) copied)
  ** (intArray.full input n original)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all = mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1))) (PreH16 : (CopyMaxState original copied n mx_2)) (PreH17 : (LcmPrefixState copied i mx_2 all)) (PreH18 : (finished_i >= n)) (PreH19 : (a ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : ((0 : Int) <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx)) (PreH29 : (retval ≠ (0 : Int))) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_2 n copied) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (n = ((@Zlength Int) (copied))) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_2 n copied)
  ** (intArray.full input n original) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_4 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((( &( "ds" ) ) + (z * sizeof(INT)))) # Int |-> ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i ( &( "ds" ) ) z (0 : Int) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (i_2 < n)) (PreH2 : (a_5 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_5)) (PreH9 : (mx_5 <= 1000000000)) (PreH10 : (all_4 = mx_5)) (PreH11 : (1 <= q_3)) (PreH12 : (q_3 <= 31623)) (PreH13 : ((q_3 * q_3) <= mx_5)) (PreH14 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH15 : ((0 : Int) <= z_2)) (PreH16 : (z_2 < 2)) (PreH17 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH18 : (1 <= d)) (PreH19 : (d <= mx_5)) (PreH20 : ((0 : Int) <= ans_3)) (PreH21 : (ans_3 <= n)) (PreH22 : ((0 : Int) <= i_2)) (PreH23 : (i_2 <= n)) (PreH24 : ((0 : Int) <= present)) (PreH25 : (present <= 1)) (PreH26 : ((0 : Int) <= count)) (PreH27 : (count <= i_2)) (PreH28 : (1 <= l)) (PreH29 : (l <= (d + 1))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n mx_5)) (PreH33 : (LcmPrefixState copied n mx_5 all_4)) (PreH34 : (Permutation copied sorted)) (PreH35 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH36 : (DivisorScanState sorted d i_2 present count l)) (PreH37 : (z < 2)) (PreH38 : (a_4 ≠ (0 : Int))) (PreH39 : (n = ((@Zlength Int) (original)))) (PreH40 : (((@Zlength Int) (copied)) = n)) (PreH41 : (((@Zlength Int) (sorted)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : (1 <= mx_4)) (PreH45 : (mx_4 <= 1000000000)) (PreH46 : (all_3 = mx_4)) (PreH47 : (1 <= q_2)) (PreH48 : (q_2 <= 31623)) (PreH49 : ((q_2 * q_2) <= mx_4)) (PreH50 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH51 : ((0 : Int) <= z)) (PreH52 : (z <= 2)) (PreH53 : ((0 : Int) <= ans_2)) (PreH54 : (ans_2 <= n)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n mx_4)) (PreH58 : (LcmPrefixState copied n mx_4 all_3)) (PreH59 : (Permutation copied sorted)) (PreH60 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH61 : ((Z.rem mx_3 q) = (0 : Int))) (PreH62 : ((q * q) <= mx_3)) (PreH63 : (a_3 ≠ (0 : Int))) (PreH64 : (n = ((@Zlength Int) (original)))) (PreH65 : (((@Zlength Int) (copied)) = n)) (PreH66 : (((@Zlength Int) (sorted)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : (1 <= mx_3)) (PreH70 : (mx_3 <= 1000000000)) (PreH71 : (all_2 = mx_3)) (PreH72 : (1 <= q)) (PreH73 : (q <= 31624)) (PreH74 : ((0 : Int) <= ans)) (PreH75 : (ans <= n)) (PreH76 : (((q - 1) * (q - 1)) <= mx_3)) (PreH77 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH79 : (CopyMaxState original copied n mx_3)) (PreH80 : (LcmPrefixState copied n mx_3 all_2)) (PreH81 : (Permutation copied sorted)) (PreH82 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH83 : (a_2 ≠ (0 : Int))) (PreH84 : (n = ((@Zlength Int) (original)))) (PreH85 : (((@Zlength Int) (copied)) = n)) (PreH86 : (((@Zlength Int) (sorted)) = n)) (PreH87 : (1 <= n)) (PreH88 : (n <= 2000)) (PreH89 : (1 <= all)) (PreH90 : (all <= 1000000000)) (PreH91 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH93 : (CopyMaxState original copied n all)) (PreH94 : (LcmPrefixState copied n all all)) (PreH95 : (Permutation copied sorted)) (PreH96 : (Permutation copied sorted)) (PreH97 : (((@Zlength Int) (sorted)) = n)) (PreH98 : (all = mx_2)) (PreH99 : (i >= n)) (PreH100 : (a_2 ≠ (0 : Int))) (PreH101 : (n = ((@Zlength Int) (original)))) (PreH102 : (((@Zlength Int) (copied)) = n)) (PreH103 : (1 <= n)) (PreH104 : (n <= 2000)) (PreH105 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH107 : (1 <= mx_2)) (PreH108 : (mx_2 <= 1000000000)) (PreH109 : ((0 : Int) <= i)) (PreH110 : (i <= n)) (PreH111 : (1 <= all)) (PreH112 : (all <= (mx_2 + 1))) (PreH113 : (CopyMaxState original copied n mx_2)) (PreH114 : (LcmPrefixState copied i mx_2 all)) (PreH115 : (finished_i >= n)) (PreH116 : (a ≠ (0 : Int))) (PreH117 : (n = ((@Zlength Int) (original)))) (PreH118 : (1 <= n)) (PreH119 : (n <= 2000)) (PreH120 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH121 : ((0 : Int) <= finished_i)) (PreH122 : (finished_i <= n)) (PreH123 : ((0 : Int) <= mx)) (PreH124 : (mx <= 1000000000)) (PreH125 : (CopyMaxState original copied finished_i mx)) (PreH126 : (retval ≠ (0 : Int))) (PreH127 : (original = input_values)) (PreH128 : (n = ((@Zlength Int) (original)))) (PreH129 : (1 <= n)) (PreH130 : (n <= 2000)) (PreH131 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (i_2 < n) ” &&
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= i_2) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d i_2 present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int |-> ((Znth i_2 sorted (0 : Int))))
  ** (intArray.missing_i a_5 i_2 (0 : Int) n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ ((Znth i_2 sorted (0 : Int)) = d) ” &&
  “ (i_2 < n) ” &&
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= i_2) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d i_2 present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int |-> ((Znth i_2 sorted (0 : Int))))
  ** (intArray.missing_i a_5 i_2 (0 : Int) n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH2 : (i_2 < n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ ((Znth i_2 sorted (0 : Int)) ≠ d) ” &&
  “ (i_2 < n) ” &&
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= i_2) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d i_2 present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int |-> ((Znth i_2 sorted (0 : Int))))
  ** (intArray.missing_i a_5 i_2 (0 : Int) n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int)) ” &&
  “ ((Znth i_2 sorted (0 : Int)) = d) ” &&
  “ (i_2 < n) ” &&
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= i_2) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d i_2 present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int |-> ((Znth i_2 sorted (0 : Int))))
  ** (intArray.missing_i a_5 i_2 (0 : Int) n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ (1 <= (Znth i_2 sorted (0 : Int))) ” &&
  “ ((Znth i_2 sorted (0 : Int)) <= d) ” &&
  “ ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int)) ” &&
  “ ((Znth i_2 sorted (0 : Int)) = d) ” &&
  “ (i_2 < n) ” &&
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= i_2) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d i_2 present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int)) ” &&
  “ ((Znth i_2 sorted (0 : Int)) ≠ d) ” &&
  “ (i_2 < n) ” &&
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= i_2) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d i_2 present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (((a_5 + (i_2 * sizeof(INT)))) # Int |-> ((Znth i_2 sorted (0 : Int))))
  ** (intArray.missing_i a_5 i_2 (0 : Int) n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_18_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((Znth i_2 sorted (0 : Int)) <= d) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l <= 9223372036854775807)) (PreH2 : (all_4 <= 9223372036854775807)) (PreH3 : (l >= (-9223372036854775808))) (PreH4 : (all_4 >= (-9223372036854775808))) (PreH5 : ((count + 1) <= INT_MAX)) (PreH6 : (present <= INT_MAX)) (PreH7 : (i_2 <= INT_MAX)) (PreH8 : (ans_3 <= INT_MAX)) (PreH9 : (d <= INT_MAX)) (PreH10 : (z_2 <= INT_MAX)) (PreH11 : (q_3 <= INT_MAX)) (PreH12 : (mx_5 <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : ((count + 1) >= INT_MIN)) (PreH15 : (present >= INT_MIN)) (PreH16 : (i_2 >= INT_MIN)) (PreH17 : (ans_3 >= INT_MIN)) (PreH18 : (d >= INT_MIN)) (PreH19 : (z_2 >= INT_MIN)) (PreH20 : (q_3 >= INT_MIN)) (PreH21 : (mx_5 >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH24 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH25 : (i_2 < n)) (PreH26 : (a_5 ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (original)))) (PreH28 : (((@Zlength Int) (copied)) = n)) (PreH29 : (((@Zlength Int) (sorted)) = n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 2000)) (PreH32 : (1 <= mx_5)) (PreH33 : (mx_5 <= 1000000000)) (PreH34 : (all_4 = mx_5)) (PreH35 : (1 <= q_3)) (PreH36 : (q_3 <= 31623)) (PreH37 : ((q_3 * q_3) <= mx_5)) (PreH38 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH39 : ((0 : Int) <= z_2)) (PreH40 : (z_2 < 2)) (PreH41 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH42 : (1 <= d)) (PreH43 : (d <= mx_5)) (PreH44 : ((0 : Int) <= ans_3)) (PreH45 : (ans_3 <= n)) (PreH46 : ((0 : Int) <= i_2)) (PreH47 : (i_2 <= n)) (PreH48 : ((0 : Int) <= present)) (PreH49 : (present <= 1)) (PreH50 : ((0 : Int) <= count)) (PreH51 : (count <= i_2)) (PreH52 : (1 <= l)) (PreH53 : (l <= (d + 1))) (PreH54 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH56 : (CopyMaxState original copied n mx_5)) (PreH57 : (LcmPrefixState copied n mx_5 all_4)) (PreH58 : (Permutation copied sorted)) (PreH59 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH60 : (DivisorScanState sorted d i_2 present count l)) (PreH61 : (z < 2)) (PreH62 : (a_4 ≠ (0 : Int))) (PreH63 : (n = ((@Zlength Int) (original)))) (PreH64 : (((@Zlength Int) (copied)) = n)) (PreH65 : (((@Zlength Int) (sorted)) = n)) (PreH66 : (1 <= n)) (PreH67 : (n <= 2000)) (PreH68 : (1 <= mx_4)) (PreH69 : (mx_4 <= 1000000000)) (PreH70 : (all_3 = mx_4)) (PreH71 : (1 <= q_2)) (PreH72 : (q_2 <= 31623)) (PreH73 : ((q_2 * q_2) <= mx_4)) (PreH74 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH75 : ((0 : Int) <= z)) (PreH76 : (z <= 2)) (PreH77 : ((0 : Int) <= ans_2)) (PreH78 : (ans_2 <= n)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_4)) (PreH82 : (LcmPrefixState copied n mx_4 all_3)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH85 : ((Z.rem mx_3 q) = (0 : Int))) (PreH86 : ((q * q) <= mx_3)) (PreH87 : (a_3 ≠ (0 : Int))) (PreH88 : (n = ((@Zlength Int) (original)))) (PreH89 : (((@Zlength Int) (copied)) = n)) (PreH90 : (((@Zlength Int) (sorted)) = n)) (PreH91 : (1 <= n)) (PreH92 : (n <= 2000)) (PreH93 : (1 <= mx_3)) (PreH94 : (mx_3 <= 1000000000)) (PreH95 : (all_2 = mx_3)) (PreH96 : (1 <= q)) (PreH97 : (q <= 31624)) (PreH98 : ((0 : Int) <= ans)) (PreH99 : (ans <= n)) (PreH100 : (((q - 1) * (q - 1)) <= mx_3)) (PreH101 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH102 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH103 : (CopyMaxState original copied n mx_3)) (PreH104 : (LcmPrefixState copied n mx_3 all_2)) (PreH105 : (Permutation copied sorted)) (PreH106 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH107 : (a_2 ≠ (0 : Int))) (PreH108 : (n = ((@Zlength Int) (original)))) (PreH109 : (((@Zlength Int) (copied)) = n)) (PreH110 : (((@Zlength Int) (sorted)) = n)) (PreH111 : (1 <= n)) (PreH112 : (n <= 2000)) (PreH113 : (1 <= all)) (PreH114 : (all <= 1000000000)) (PreH115 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH116 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH117 : (CopyMaxState original copied n all)) (PreH118 : (LcmPrefixState copied n all all)) (PreH119 : (Permutation copied sorted)) (PreH120 : (Permutation copied sorted)) (PreH121 : (((@Zlength Int) (sorted)) = n)) (PreH122 : (all = mx_2)) (PreH123 : (i >= n)) (PreH124 : (a_2 ≠ (0 : Int))) (PreH125 : (n = ((@Zlength Int) (original)))) (PreH126 : (((@Zlength Int) (copied)) = n)) (PreH127 : (1 <= n)) (PreH128 : (n <= 2000)) (PreH129 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH130 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH131 : (1 <= mx_2)) (PreH132 : (mx_2 <= 1000000000)) (PreH133 : ((0 : Int) <= i)) (PreH134 : (i <= n)) (PreH135 : (1 <= all)) (PreH136 : (all <= (mx_2 + 1))) (PreH137 : (CopyMaxState original copied n mx_2)) (PreH138 : (LcmPrefixState copied i mx_2 all)) (PreH139 : (finished_i >= n)) (PreH140 : (a ≠ (0 : Int))) (PreH141 : (n = ((@Zlength Int) (original)))) (PreH142 : (1 <= n)) (PreH143 : (n <= 2000)) (PreH144 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH145 : ((0 : Int) <= finished_i)) (PreH146 : (finished_i <= n)) (PreH147 : ((0 : Int) <= mx)) (PreH148 : (mx <= 1000000000)) (PreH149 : (CopyMaxState original copied finished_i mx)) (PreH150 : (retval ≠ (0 : Int))) (PreH151 : (original = input_values)) (PreH152 : (n = ((@Zlength Int) (original)))) (PreH153 : (1 <= n)) (PreH154 : (n <= 2000)) (PreH155 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((Znth i_2 sorted (0 : Int)) <= d) ”
)

noncomputable def solver_partial_solve_wit_18_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l <= 9223372036854775807)) (PreH2 : (all_4 <= 9223372036854775807)) (PreH3 : (l >= (-9223372036854775808))) (PreH4 : (all_4 >= (-9223372036854775808))) (PreH5 : ((count + 1) <= INT_MAX)) (PreH6 : (present <= INT_MAX)) (PreH7 : (i_2 <= INT_MAX)) (PreH8 : (ans_3 <= INT_MAX)) (PreH9 : (d <= INT_MAX)) (PreH10 : (z_2 <= INT_MAX)) (PreH11 : (q_3 <= INT_MAX)) (PreH12 : (mx_5 <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : ((count + 1) >= INT_MIN)) (PreH15 : (present >= INT_MIN)) (PreH16 : (i_2 >= INT_MIN)) (PreH17 : (ans_3 >= INT_MIN)) (PreH18 : (d >= INT_MIN)) (PreH19 : (z_2 >= INT_MIN)) (PreH20 : (q_3 >= INT_MIN)) (PreH21 : (mx_5 >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH24 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH25 : (i_2 < n)) (PreH26 : (a_5 ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (original)))) (PreH28 : (((@Zlength Int) (copied)) = n)) (PreH29 : (((@Zlength Int) (sorted)) = n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 2000)) (PreH32 : (1 <= mx_5)) (PreH33 : (mx_5 <= 1000000000)) (PreH34 : (all_4 = mx_5)) (PreH35 : (1 <= q_3)) (PreH36 : (q_3 <= 31623)) (PreH37 : ((q_3 * q_3) <= mx_5)) (PreH38 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH39 : ((0 : Int) <= z_2)) (PreH40 : (z_2 < 2)) (PreH41 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH42 : (1 <= d)) (PreH43 : (d <= mx_5)) (PreH44 : ((0 : Int) <= ans_3)) (PreH45 : (ans_3 <= n)) (PreH46 : ((0 : Int) <= i_2)) (PreH47 : (i_2 <= n)) (PreH48 : ((0 : Int) <= present)) (PreH49 : (present <= 1)) (PreH50 : ((0 : Int) <= count)) (PreH51 : (count <= i_2)) (PreH52 : (1 <= l)) (PreH53 : (l <= (d + 1))) (PreH54 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH56 : (CopyMaxState original copied n mx_5)) (PreH57 : (LcmPrefixState copied n mx_5 all_4)) (PreH58 : (Permutation copied sorted)) (PreH59 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH60 : (DivisorScanState sorted d i_2 present count l)) (PreH61 : (z < 2)) (PreH62 : (a_4 ≠ (0 : Int))) (PreH63 : (n = ((@Zlength Int) (original)))) (PreH64 : (((@Zlength Int) (copied)) = n)) (PreH65 : (((@Zlength Int) (sorted)) = n)) (PreH66 : (1 <= n)) (PreH67 : (n <= 2000)) (PreH68 : (1 <= mx_4)) (PreH69 : (mx_4 <= 1000000000)) (PreH70 : (all_3 = mx_4)) (PreH71 : (1 <= q_2)) (PreH72 : (q_2 <= 31623)) (PreH73 : ((q_2 * q_2) <= mx_4)) (PreH74 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH75 : ((0 : Int) <= z)) (PreH76 : (z <= 2)) (PreH77 : ((0 : Int) <= ans_2)) (PreH78 : (ans_2 <= n)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_4)) (PreH82 : (LcmPrefixState copied n mx_4 all_3)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH85 : ((Z.rem mx_3 q) = (0 : Int))) (PreH86 : ((q * q) <= mx_3)) (PreH87 : (a_3 ≠ (0 : Int))) (PreH88 : (n = ((@Zlength Int) (original)))) (PreH89 : (((@Zlength Int) (copied)) = n)) (PreH90 : (((@Zlength Int) (sorted)) = n)) (PreH91 : (1 <= n)) (PreH92 : (n <= 2000)) (PreH93 : (1 <= mx_3)) (PreH94 : (mx_3 <= 1000000000)) (PreH95 : (all_2 = mx_3)) (PreH96 : (1 <= q)) (PreH97 : (q <= 31624)) (PreH98 : ((0 : Int) <= ans)) (PreH99 : (ans <= n)) (PreH100 : (((q - 1) * (q - 1)) <= mx_3)) (PreH101 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH102 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH103 : (CopyMaxState original copied n mx_3)) (PreH104 : (LcmPrefixState copied n mx_3 all_2)) (PreH105 : (Permutation copied sorted)) (PreH106 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH107 : (a_2 ≠ (0 : Int))) (PreH108 : (n = ((@Zlength Int) (original)))) (PreH109 : (((@Zlength Int) (copied)) = n)) (PreH110 : (((@Zlength Int) (sorted)) = n)) (PreH111 : (1 <= n)) (PreH112 : (n <= 2000)) (PreH113 : (1 <= all)) (PreH114 : (all <= 1000000000)) (PreH115 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH116 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH117 : (CopyMaxState original copied n all)) (PreH118 : (LcmPrefixState copied n all all)) (PreH119 : (Permutation copied sorted)) (PreH120 : (Permutation copied sorted)) (PreH121 : (((@Zlength Int) (sorted)) = n)) (PreH122 : (all = mx_2)) (PreH123 : (i >= n)) (PreH124 : (a_2 ≠ (0 : Int))) (PreH125 : (n = ((@Zlength Int) (original)))) (PreH126 : (((@Zlength Int) (copied)) = n)) (PreH127 : (1 <= n)) (PreH128 : (n <= 2000)) (PreH129 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH130 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH131 : (1 <= mx_2)) (PreH132 : (mx_2 <= 1000000000)) (PreH133 : ((0 : Int) <= i)) (PreH134 : (i <= n)) (PreH135 : (1 <= all)) (PreH136 : (all <= (mx_2 + 1))) (PreH137 : (CopyMaxState original copied n mx_2)) (PreH138 : (LcmPrefixState copied i mx_2 all)) (PreH139 : (finished_i >= n)) (PreH140 : (a ≠ (0 : Int))) (PreH141 : (n = ((@Zlength Int) (original)))) (PreH142 : (1 <= n)) (PreH143 : (n <= 2000)) (PreH144 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH145 : ((0 : Int) <= finished_i)) (PreH146 : (finished_i <= n)) (PreH147 : ((0 : Int) <= mx)) (PreH148 : (mx <= 1000000000)) (PreH149 : (CopyMaxState original copied finished_i mx)) (PreH150 : (retval ≠ (0 : Int))) (PreH151 : (original = input_values)) (PreH152 : (n = ((@Zlength Int) (original)))) (PreH153 : (1 <= n)) (PreH154 : (n <= 2000)) (PreH155 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
  “ ((Znth i_2 sorted (0 : Int)) <= d) ”

noncomputable def solver_partial_solve_wit_18_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ (1 <= (Znth i_2 sorted (0 : Int))) ” &&
  “ ((Znth i_2 sorted (0 : Int)) <= d) ” &&
  “ ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int)) ” &&
  “ ((Znth i_2 sorted (0 : Int)) ≠ d) ” &&
  “ (i_2 < n) ” &&
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= i_2) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d i_2 present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int)))) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_18_pure (programVariables := programVariables) -> solver_partial_solve_wit_18_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : (a_3 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= all_2)) (PreH7 : (all_2 <= 1000000000)) (PreH8 : (all_2 = all_2)) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= n)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original ans)) (PreH12 : ((q * q) > mx_3)) (PreH13 : (a_3 ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (((@Zlength Int) (copied)) = n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (1 <= n)) (PreH18 : (n <= 2000)) (PreH19 : (1 <= mx_3)) (PreH20 : (mx_3 <= 1000000000)) (PreH21 : (all_2 = mx_3)) (PreH22 : (1 <= q)) (PreH23 : (q <= 31624)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= n)) (PreH26 : (((q - 1) * (q - 1)) <= mx_3)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH29 : (CopyMaxState original copied n mx_3)) (PreH30 : (LcmPrefixState copied n mx_3 all_2)) (PreH31 : (Permutation copied sorted)) (PreH32 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH33 : (a_2 ≠ (0 : Int))) (PreH34 : (n = ((@Zlength Int) (original)))) (PreH35 : (((@Zlength Int) (copied)) = n)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : (1 <= all)) (PreH40 : (all <= 1000000000)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n all)) (PreH44 : (LcmPrefixState copied n all all)) (PreH45 : (Permutation copied sorted)) (PreH46 : (Permutation copied sorted)) (PreH47 : (((@Zlength Int) (sorted)) = n)) (PreH48 : (all = mx_2)) (PreH49 : (i >= n)) (PreH50 : (a_2 ≠ (0 : Int))) (PreH51 : (n = ((@Zlength Int) (original)))) (PreH52 : (((@Zlength Int) (copied)) = n)) (PreH53 : (1 <= n)) (PreH54 : (n <= 2000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH57 : (1 <= mx_2)) (PreH58 : (mx_2 <= 1000000000)) (PreH59 : ((0 : Int) <= i)) (PreH60 : (i <= n)) (PreH61 : (1 <= all)) (PreH62 : (all <= (mx_2 + 1))) (PreH63 : (CopyMaxState original copied n mx_2)) (PreH64 : (LcmPrefixState copied i mx_2 all)) (PreH65 : (finished_i >= n)) (PreH66 : (a ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH71 : ((0 : Int) <= finished_i)) (PreH72 : (finished_i <= n)) (PreH73 : ((0 : Int) <= mx)) (PreH74 : (mx <= 1000000000)) (PreH75 : (CopyMaxState original copied finished_i mx)) (PreH76 : (retval ≠ (0 : Int))) (PreH77 : (original = input_values)) (PreH78 : (n = ((@Zlength Int) (original)))) (PreH79 : (1 <= n)) (PreH80 : (n <= 2000)) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
(  (intArray.full input n original)
  ** (intArray.full a_3 n sorted) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))
|--
(  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all_2) ” &&
  “ (all_2 <= 1000000000) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original ans) ” &&
  “ ((q * q) > mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_3 ((@Zlength Int) (input_values)) sorted)
  ** (intArray.full input n original) &&
(naive_C_Rules.func_ptr_spec ( &( "cmp_int" ) ) (fun F =>
ALL vx : Int,
ALL vy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (CompareResult vx vy retval_2) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy)))) F)))

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (copied : (List Int)) (finished_i : Int) (a : Int) ,
forall (PreH1 : (finished_i = n)) (PreH2 : (((@Zlength Int) (copied)) = finished_i)) ,
  (intArray.seg a (0 : Int) finished_i copied)
|--
  (intArray.full a n copied)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1 (programVariables := programVariables)
  proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_1 : lcm_cap_safety_wit_1 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_2 : lcm_cap_safety_wit_2 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_3 : lcm_cap_safety_wit_3 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_4 : lcm_cap_safety_wit_4 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_6 : lcm_cap_safety_wit_6 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_7 : lcm_cap_safety_wit_7 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_8 : lcm_cap_safety_wit_8 (programVariables := programVariables)
  proof_of_lcm_cap_partial_solve_wit_1 : lcm_cap_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_cmp_int_safety_wit_1 : cmp_int_safety_wit_1 (programVariables := programVariables)
  proof_of_cmp_int_safety_wit_2 : cmp_int_safety_wit_2 (programVariables := programVariables)
  proof_of_cmp_int_safety_wit_3 : cmp_int_safety_wit_3 (programVariables := programVariables)
  proof_of_cmp_int_safety_wit_4 : cmp_int_safety_wit_4 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)
  proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2 (programVariables := programVariables)
  proof_of_gcdll_return_wit_1 : gcdll_return_wit_1 (programVariables := programVariables)
  proof_of_lcm_cap_safety_wit_5 : lcm_cap_safety_wit_5 (programVariables := programVariables)
  proof_of_lcm_cap_entail_wit_1 : lcm_cap_entail_wit_1 (programVariables := programVariables)
  proof_of_lcm_cap_return_wit_1 : lcm_cap_return_wit_1 (programVariables := programVariables)
  proof_of_lcm_cap_return_wit_2 : lcm_cap_return_wit_2 (programVariables := programVariables)
  proof_of_lcm_cap_return_wit_3 : lcm_cap_return_wit_3 (programVariables := programVariables)
  proof_of_cmp_int_return_wit_1 : cmp_int_return_wit_1 (programVariables := programVariables)
  proof_of_cmp_int_return_wit_2 : cmp_int_return_wit_2 (programVariables := programVariables)
  proof_of_cmp_int_return_wit_3 : cmp_int_return_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8_pure : solver_partial_solve_wit_8_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18_pure : solver_partial_solve_wit_18_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal
