import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P037_1875C_jellyfish_and_green_apple_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((( &( "t" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "b" ) )) # Int64 |-> (b_2))
|--
  “ ((a_2 ≠ (-9223372036854775808)) ∨ (b_2 ≠ (-1))) ” &&
  “ (b_2 ≠ (0 : Int)) ”

noncomputable def gcdll_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) ,
  TT && emp 
|--
  “ (1 <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ ((GcdValue (a) (b)) = (GcdValue (a) (b))) ”
  &&  emp

noncomputable def gcdll_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= b_2) ” &&
  “ (b_2 <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ”
  &&  emp
)

noncomputable def gcdll_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b)))

noncomputable def gcdll_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((Z.rem a_2 b_2) <= 1000000000)

noncomputable def gcdll_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem a_2 b_2))

noncomputable def gcdll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
)

noncomputable def gcdll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  (a_2 = (GcdValue (a) (b)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((m ≠ (-9223372036854775808)) ∨ (retval ≠ (-1))) ” &&
  “ (retval ≠ (0 : Int)) ”
) ∨
(
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((m ≠ (-9223372036854775808)) ∨ (retval ≠ (-1))) ” &&
  “ (retval ≠ (0 : Int)) ”
)

noncomputable def solver_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((m ≠ (-9223372036854775808)) ∨ (retval ≠ (-1))) ”

noncomputable def solver_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (retval ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (((Z.quot m retval) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot m retval) - 1)) ”
) ∨
(
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (((Z.quot m retval) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot m retval) - 1)) ”
)

noncomputable def solver_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (((Z.quot m retval) - 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((-9223372036854775808) <= ((Z.quot m retval) - 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) ≠ (0 : Int))) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) ≠ (0 : Int))) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((n ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  ((( &( "answer" ) )) # Int64 |->_)
  ** ((( &( "d" ) )) # Int64 |-> ((Z.quot m retval)))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.rem n m)))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((answer + n_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + n_2)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + n_2)))
|--
  “ (((2 * n_2) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + n_2)))
|--
  “ ((2 * n_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n_2)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + n_2)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((Z.quot m retval) = (Z.quot m (GcdValue (n) (m)))) ” &&
  “ (PowerOfTwo (Z.quot m retval)) ” &&
  “ ((0 : Int) <= (Z.rem n m)) ” &&
  “ ((Z.rem n m) < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30000000000) ” &&
  “ (DyadicRemainderPrefix (Z.rem n m) m (Z.rem n m) (0 : Int)) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  TT && emp 
|--
  “ (DyadicRemainderPrefix (Z.rem n m) m (Z.rem n m) (0 : Int)) ” &&
  “ ((Z.rem n m) < m) ” &&
  “ ((0 : Int) <= (Z.rem n m)) ” &&
  “ (PowerOfTwo (Z.quot m retval)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  (DyadicRemainderPrefix (Z.rem n m) m (Z.rem n m) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  ((Z.rem n m) < m)

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  ((0 : Int) <= (Z.rem n m))

noncomputable def solver_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) = (0 : Int))) ,
  (PowerOfTwo (Z.quot m retval))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (d = (Z.quot m (GcdValue (n) (m)))) ” &&
  “ (PowerOfTwo d) ” &&
  “ ((0 : Int) <= (Z.rem (2 * n_2) m)) ” &&
  “ ((Z.rem (2 * n_2) m) < m) ” &&
  “ ((0 : Int) <= (answer + n_2)) ” &&
  “ ((answer + n_2) <= 30000000000) ” &&
  “ (DyadicRemainderPrefix (Z.rem n m) m (Z.rem (2 * n_2) m) (answer + n_2)) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (DyadicRemainderPrefix (Z.rem n m) m (Z.rem (2 * n_2) m) (answer + n_2)) ” &&
  “ ((answer + n_2) <= 30000000000) ” &&
  “ ((Z.rem (2 * n_2) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (2 * n_2) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  (DyadicRemainderPrefix (Z.rem n m) m (Z.rem (2 * n_2) m) (answer + n_2))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  ((answer + n_2) <= 30000000000)

noncomputable def solver_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  ((Z.rem (2 * n_2) m) < m)

noncomputable def solver_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (2 * n_2) m))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.Spec  n m answer) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.Spec  n m answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (d : Int) (n_2 : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (Z.quot m (GcdValue (n) (m))))) (PreH6 : (PowerOfTwo d)) (PreH7 : ((0 : Int) <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (Z.rem n m) m n_2 answer)) (PreH12 : (n_2 = (0 : Int))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.Spec  n m answer)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.Spec  n m (-1)) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.Spec  n m (-1)) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (Z.quot m retval) ((Z.quot m retval) - 1)) ≠ (0 : Int))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.Spec  n m (-1))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1 (programVariables := programVariables)
  proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2 (programVariables := programVariables)
  proof_of_gcdll_return_wit_1 : gcdll_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_goal
