import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P091_1063D_candies_for_children_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def maxll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a > b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MaxResult a b a) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a > b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MaxResult a b a) ”
  &&  emp
)

noncomputable def maxll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  (MaxResult a b a)

noncomputable def maxll_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MaxResult a b b) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MaxResult a b b) ”
  &&  emp
)

noncomputable def maxll_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  (MaxResult a b b)

noncomputable def minll_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MinResult a b a) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MinResult a b a) ”
  &&  emp
)

noncomputable def minll_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a < b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  (MinResult a b a)

noncomputable def minll_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MinResult a b b) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (MinResult a b b) ”
  &&  emp
)

noncomputable def minll_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a >= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)) ,
  (MinResult a b b)

noncomputable def ceildiv_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : ((-1000000000000) <= a)) (PreH2 : (a <= 1000000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000000)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def ceildiv_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
|--
  “ ((a ≠ (-9223372036854775808)) ∨ (b ≠ (-1))) ” &&
  “ (b ≠ (0 : Int)) ”

noncomputable def ceildiv_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
|--
  “ ((((a + b) - 1) ≠ (-9223372036854775808)) ∨ (b ≠ (-1))) ” &&
  “ (b ≠ (0 : Int)) ”

noncomputable def ceildiv_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
|--
  “ (((a + b) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((a + b) - 1)) ”

noncomputable def ceildiv_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
|--
  “ ((a + b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a + b)) ”

noncomputable def ceildiv_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def ceildiv_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ ((((Z.quot ((a + b) - 1) b) - 1) * b) < a) ” &&
  “ (a <= ((Z.quot ((a + b) - 1) b) * b)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (a <= ((Z.quot ((a + b) - 1) b) * b)) ” &&
  “ ((((Z.quot ((a + b) - 1) b) - 1) * b) < a) ”
  &&  emp
)

noncomputable def ceildiv_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  (a <= ((Z.quot ((a + b) - 1) b) * b))

noncomputable def ceildiv_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  ((((Z.quot ((a + b) - 1) b) - 1) * b) < a)

noncomputable def ceildiv_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ ((((Z.quot a b) - 1) * b) < a) ” &&
  “ (a <= ((Z.quot a b) * b)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  TT && emp 
|--
  “ (a <= ((Z.quot a b) * b)) ” &&
  “ ((((Z.quot a b) - 1) * b) < a) ”
  &&  emp
)

noncomputable def ceildiv_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  (a <= ((Z.quot a b) * b))

noncomputable def ceildiv_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)) ,
  ((((Z.quot a b) - 1) * b) < a)

noncomputable def check_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= x)) (PreH4 : (x <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (n <= L)) (PreH8 : (L <= R_2)) (PreH9 : (R_2 <= (2 * n))) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (k - 1))) (PreH12 : (QuotientBlock k L R_2 q)) (PreH13 : ((-1) <= old_best)) (PreH14 : (old_best <= n)) (PreH15 : ((0 : Int) <= add)) (PreH16 : (add <= 1)) (PreH17 : (CandySearchBlock n x k L R_2 add old_best)) ,
  ((( &( "c" ) )) # Int64 |->_)
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (((k - x) + add) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((k - x) + add)) ”

noncomputable def check_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= x)) (PreH4 : (x <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (n <= L)) (PreH8 : (L <= R_2)) (PreH9 : (R_2 <= (2 * n))) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (k - 1))) (PreH12 : (QuotientBlock k L R_2 q)) (PreH13 : ((-1) <= old_best)) (PreH14 : (old_best <= n)) (PreH15 : ((0 : Int) <= add)) (PreH16 : (add <= 1)) (PreH17 : (CandySearchBlock n x k L R_2 add old_best)) ,
  ((( &( "c" ) )) # Int64 |->_)
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((k - x) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - x)) ”

noncomputable def check_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) ≠ (-9223372036854775808)) ∨ (q ≠ (-1))) ” &&
  “ (q ≠ (0 : Int)) ”

noncomputable def check_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (((((k - x) + add) - 1) ≠ (-9223372036854775808)) ∨ (q ≠ (-1))) ” &&
  “ (q ≠ (0 : Int)) ”

noncomputable def check_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) - 1)) ”

noncomputable def check_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) - x) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) - x)) ”

noncomputable def check_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH2 : (add = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) - x) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) - x)) ”

noncomputable def check_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add = (0 : Int))) (PreH2 : (((k - x) + add) >= 1)) (PreH3 : (add ≠ (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n))) (PreH13 : ((0 : Int) <= q)) (PreH14 : (q <= (k - 1))) (PreH15 : (QuotientBlock k L R_2 q)) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : ((0 : Int) <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best)) (PreH21 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ False ”

noncomputable def check_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add ≠ (0 : Int))) (PreH2 : (add = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ False ”

noncomputable def check_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add = (0 : Int))) (PreH2 : (add = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + n)) ”

noncomputable def check_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH5 : (add = (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH5 : (add = (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + n)) ”

noncomputable def check_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH5 : (add = (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (((k - x) + add) >= (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (((k - x) + add) >= (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + n)) ”

noncomputable def check_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (((k - x) + add) >= (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (((k - x) + add) >= 1)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (((k - x) + add) >= 1)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + n)) ”

noncomputable def check_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (((k - x) + add) >= 1)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((((k - x) + add) + (2 * n)) - x) ≠ (-9223372036854775808)) ∨ ((q + 1) ≠ (-1))) ” &&
  “ ((q + 1) ≠ (0 : Int)) ”

noncomputable def check_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (((((k - x) + add) + (2 * n)) - x) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((k - x) + add) + (2 * n)) - x)) ”

noncomputable def check_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + (2 * n)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + (2 * n))) ”

noncomputable def check_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def check_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def check_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((((k - x) + add) + (2 * n)) - x) ≠ (-9223372036854775808)) ∨ ((q + 1) ≠ (-1))) ” &&
  “ ((q + 1) ≠ (0 : Int)) ”

noncomputable def check_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (((((k - x) + add) + (2 * n)) - x) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((k - x) + add) + (2 * n)) - x)) ”

noncomputable def check_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + (2 * n)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + (2 * n))) ”

noncomputable def check_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def check_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def check_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((((k - x) + add) + (2 * n)) - x) ≠ (-9223372036854775808)) ∨ ((q + 1) ≠ (-1))) ” &&
  “ ((q + 1) ≠ (0 : Int)) ”

noncomputable def check_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (((((k - x) + add) + (2 * n)) - x) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((k - x) + add) + (2 * n)) - x)) ”

noncomputable def check_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + (2 * n)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + (2 * n))) ”

noncomputable def check_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def check_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def check_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((((k - x) + add) + (2 * n)) - x) ≠ (-9223372036854775808)) ∨ ((q + 1) ≠ (-1))) ” &&
  “ ((q + 1) ≠ (0 : Int)) ”

noncomputable def check_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((q + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (q + 1)) ”

noncomputable def check_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (((((k - x) + add) + (2 * n)) - x) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((k - x) + add) + (2 * n)) - x)) ”

noncomputable def check_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((((k - x) + add) + (2 * n)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((k - x) + add) + (2 * n))) ”

noncomputable def check_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def check_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def check_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : ((0 : Int) <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x) + add))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) ,
  ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "c" ) )) # Int64 |-> (c))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((hi - n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (hi - n)) ”

noncomputable def check_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((hi - n) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : ((0 : Int) <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x) + add))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) ,
  ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "c" ) )) # Int64 |-> (c))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((hi - n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (hi - n)) ”

noncomputable def check_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH9 : (add ≠ (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (((k - x) + add) = ((k - x) + add)) ” &&
  “ (L <= retval_5) ” &&
  “ (retval_6 <= R_2) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ”
  &&  ((best) # Int64 |-> (old_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH9 : (add ≠ (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6) ” &&
  “ (retval_6 <= R_2) ” &&
  “ (L <= retval_5) ”
  &&  emp
)

noncomputable def check_entail_wit_1_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH9 : (add ≠ (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6)

noncomputable def check_entail_wit_1_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH9 : (add ≠ (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  (retval_6 <= R_2)

noncomputable def check_entail_wit_1_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH9 : (add ≠ (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  (L <= retval_5)

noncomputable def check_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH9 : (add = (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (((k - x) + add) = ((k - x) + add)) ” &&
  “ (L <= retval_5) ” &&
  “ (retval_6 <= R_2) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ”
  &&  ((best) # Int64 |-> (old_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH9 : (add = (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 q (0 : Int) retval_5 retval_6) ” &&
  “ (retval_6 <= R_2) ” &&
  “ (L <= retval_5) ”
  &&  emp
)

noncomputable def check_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH9 : (add = (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  (CandyFeasibleInterval n x k L R_2 q (0 : Int) retval_5 retval_6)

noncomputable def check_entail_wit_1_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH9 : (add = (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  (retval_6 <= R_2)

noncomputable def check_entail_wit_1_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) (retval_6 : Int) ,
forall (PreH1 : (MinResult retval (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_6)) (PreH2 : (MaxResult retval_3 retval_4 retval_5)) (PreH3 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH5 : (MaxResult L retval_2 retval_3)) (PreH6 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH7 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH8 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH9 : (add = (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n))) (PreH19 : ((0 : Int) <= q)) (PreH20 : (q <= (k - 1))) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : ((0 : Int) <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best)) (PreH27 : (q ≠ (0 : Int))) ,
  (L <= retval_5)

noncomputable def check_entail_wit_1_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (((k - x) + add) >= (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (((k - x) + add) = ((k - x) + add)) ” &&
  “ (L <= retval_2) ” &&
  “ (retval_3 <= R_2) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ (CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ”
  &&  ((best) # Int64 |-> (old_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (((k - x) + add) >= (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 (0 : Int) (0 : Int) retval_2 retval_3) ” &&
  “ (retval_3 <= R_2) ” &&
  “ (L <= retval_2) ”
  &&  emp
)

noncomputable def check_entail_wit_1_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (((k - x) + add) >= (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  (CandyFeasibleInterval n x k L R_2 (0 : Int) (0 : Int) retval_2 retval_3)

noncomputable def check_entail_wit_1_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (((k - x) + add) >= (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  (retval_3 <= R_2)

noncomputable def check_entail_wit_1_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (((k - x) + add) >= (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  (L <= retval_2)

noncomputable def check_entail_wit_1_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (add ≠ (0 : Int))) (PreH7 : (((k - x) + add) >= 1)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (((k - x) + add) = ((k - x) + add)) ” &&
  “ (L <= retval_2) ” &&
  “ (retval_3 <= R_2) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ (CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ”
  &&  ((best) # Int64 |-> (old_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (add ≠ (0 : Int))) (PreH7 : (((k - x) + add) >= 1)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 (0 : Int) add retval_2 retval_3) ” &&
  “ (retval_3 <= R_2) ” &&
  “ (L <= retval_2) ”
  &&  emp
)

noncomputable def check_entail_wit_1_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (add ≠ (0 : Int))) (PreH7 : (((k - x) + add) >= 1)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  (CandyFeasibleInterval n x k L R_2 (0 : Int) add retval_2 retval_3)

noncomputable def check_entail_wit_1_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (add ≠ (0 : Int))) (PreH7 : (((k - x) + add) >= 1)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  (retval_3 <= R_2)

noncomputable def check_entail_wit_1_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) retval_3)) (PreH2 : (MaxResult L retval retval_2)) (PreH3 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH4 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH5 : (((k - x) + add) <= x)) (PreH6 : (add ≠ (0 : Int))) (PreH7 : (((k - x) + add) >= 1)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q = (0 : Int))) ,
  (L <= retval_2)

noncomputable def check_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) < (0 : Int))) (PreH2 : (add = (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n))) (PreH13 : ((0 : Int) <= q)) (PreH14 : (q <= (k - 1))) (PreH15 : (QuotientBlock k L R_2 q)) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : ((0 : Int) <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best)) (PreH21 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) < (0 : Int))) (PreH2 : (add = (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n))) (PreH13 : ((0 : Int) <= q)) (PreH14 : (q <= (k - 1))) (PreH15 : (QuotientBlock k L R_2 q)) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : ((0 : Int) <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best)) (PreH21 : (q = (0 : Int))) ,
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 ((0 : Int) + 1) old_best) ”
  &&  emp
)

noncomputable def check_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) < (0 : Int))) (PreH2 : (add = (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n))) (PreH13 : ((0 : Int) <= q)) (PreH14 : (q <= (k - 1))) (PreH15 : (QuotientBlock k L R_2 q)) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : ((0 : Int) <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best)) (PreH21 : (q = (0 : Int))) ,
  (CandySearchBlock n x k L R_2 ((0 : Int) + 1) old_best)

noncomputable def check_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) < 1)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) < 1)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q = (0 : Int))) ,
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1) old_best) ”
  &&  emp
)

noncomputable def check_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) < 1)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q = (0 : Int))) ,
  (CandySearchBlock n x k L R_2 (add + 1) old_best)

noncomputable def check_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) > x)) (PreH2 : (((k - x) + add) >= (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) > x)) (PreH2 : (((k - x) + add) >= (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 ((0 : Int) + 1) old_best) ”
  &&  emp
)

noncomputable def check_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) > x)) (PreH2 : (((k - x) + add) >= (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  (CandySearchBlock n x k L R_2 ((0 : Int) + 1) old_best)

noncomputable def check_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) > x)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (((k - x) + add) >= 1)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) > x)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (((k - x) + add) >= 1)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1) old_best) ”
  &&  emp
)

noncomputable def check_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) ,
forall (PreH1 : (((k - x) + add) > x)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (((k - x) + add) >= 1)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  (CandySearchBlock n x k L R_2 (add + 1) old_best)

noncomputable def check_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((hi - n) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : ((0 : Int) <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x) + add))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) ,
  ((best) # Int64 |-> ((hi - n)))
|--
  EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((hi - n) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : ((0 : Int) <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x) + add))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) ,
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1) (hi - n)) ”
  &&  emp
)

noncomputable def check_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((hi - n) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : ((0 : Int) <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x) + add))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) ,
  (CandySearchBlock n x k L R_2 (add + 1) (hi - n))

noncomputable def check_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : ((0 : Int) <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x) + add))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) ,
  ((best) # Int64 |-> (old_best))
|--
  EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : ((0 : Int) <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x) + add))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) ,
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1) old_best) ”
  &&  emp
)

noncomputable def check_return_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : ((0 : Int) <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x) + add))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) ,
  (CandySearchBlock n x k L R_2 (add + 1) old_best)

noncomputable def check_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((hi - n) <= old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : ((0 : Int) <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x) + add))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) ,
  ((best) # Int64 |-> (old_best))
|--
  EX new_best : Int,
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k L R_2 (add + 1) new_best) ”
  &&  ((best) # Int64 |-> (new_best))
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((hi - n) <= old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : ((0 : Int) <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x) + add))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) ,
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1) old_best) ”
  &&  emp
)

noncomputable def check_return_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (c : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((hi - n) <= old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : ((0 : Int) <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x) + add))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q)) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) ,
  (CandySearchBlock n x k L R_2 (add + 1) old_best)

noncomputable def check_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot (((k - x) + add) - 1) q) <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot (((k - x) + add) - 1) q)) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (((k - x) + add) <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (R_2 <= 9223372036854775807)) (PreH10 : (old_best >= (-9223372036854775808))) (PreH11 : (add >= (-9223372036854775808))) (PreH12 : (k >= (-9223372036854775808))) (PreH13 : (x >= (-9223372036854775808))) (PreH14 : (n >= (-9223372036854775808))) (PreH15 : (q >= (-9223372036854775808))) (PreH16 : (((k - x) + add) >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (add ≠ (0 : Int))) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n))) (PreH29 : ((0 : Int) <= q)) (PreH30 : (q <= (k - 1))) (PreH31 : (QuotientBlock k L R_2 q)) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : ((0 : Int) <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best)) (PreH37 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot (((k - x) + add) - 1) q)) ” &&
  “ ((Z.quot (((k - x) + add) - 1) q) <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (((k - x) + add) <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (R_2 <= 9223372036854775807)) (PreH10 : (old_best >= (-9223372036854775808))) (PreH11 : (add >= (-9223372036854775808))) (PreH12 : (k >= (-9223372036854775808))) (PreH13 : (x >= (-9223372036854775808))) (PreH14 : (n >= (-9223372036854775808))) (PreH15 : (q >= (-9223372036854775808))) (PreH16 : (((k - x) + add) >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (add ≠ (0 : Int))) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n))) (PreH29 : ((0 : Int) <= q)) (PreH30 : (q <= (k - 1))) (PreH31 : (QuotientBlock k L R_2 q)) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : ((0 : Int) <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best)) (PreH37 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot (((k - x) + add) - 1) q)) ”

noncomputable def check_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (((k - x) + add) <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (R_2 <= 9223372036854775807)) (PreH10 : (old_best >= (-9223372036854775808))) (PreH11 : (add >= (-9223372036854775808))) (PreH12 : (k >= (-9223372036854775808))) (PreH13 : (x >= (-9223372036854775808))) (PreH14 : (n >= (-9223372036854775808))) (PreH15 : (q >= (-9223372036854775808))) (PreH16 : (((k - x) + add) >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (add ≠ (0 : Int))) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n))) (PreH29 : ((0 : Int) <= q)) (PreH30 : (q <= (k - 1))) (PreH31 : (QuotientBlock k L R_2 q)) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : ((0 : Int) <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best)) (PreH37 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot (((k - x) + add) - 1) q) <= 1000000000000) ”

noncomputable def check_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= R_2) ” &&
  “ (R_2 <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot (((k - x) + add) - 1) q)) ” &&
  “ ((Z.quot (((k - x) + add) - 1) q) <= 1000000000000) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_1_pure (programVariables := programVariables) -> check_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def check_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((k - x) + (0 : Int)) q) <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((k - x) + (0 : Int)) q)) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (((k - x) + add) <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (R_2 <= 9223372036854775807)) (PreH10 : (old_best >= (-9223372036854775808))) (PreH11 : (add >= (-9223372036854775808))) (PreH12 : (k >= (-9223372036854775808))) (PreH13 : (x >= (-9223372036854775808))) (PreH14 : (n >= (-9223372036854775808))) (PreH15 : (q >= (-9223372036854775808))) (PreH16 : (((k - x) + add) >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (add = (0 : Int))) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n))) (PreH29 : ((0 : Int) <= q)) (PreH30 : (q <= (k - 1))) (PreH31 : (QuotientBlock k L R_2 q)) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : ((0 : Int) <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best)) (PreH37 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((k - x) + (0 : Int)) q)) ” &&
  “ ((Z.quot ((k - x) + (0 : Int)) q) <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (((k - x) + add) <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (R_2 <= 9223372036854775807)) (PreH10 : (old_best >= (-9223372036854775808))) (PreH11 : (add >= (-9223372036854775808))) (PreH12 : (k >= (-9223372036854775808))) (PreH13 : (x >= (-9223372036854775808))) (PreH14 : (n >= (-9223372036854775808))) (PreH15 : (q >= (-9223372036854775808))) (PreH16 : (((k - x) + add) >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (add = (0 : Int))) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n))) (PreH29 : ((0 : Int) <= q)) (PreH30 : (q <= (k - 1))) (PreH31 : (QuotientBlock k L R_2 q)) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : ((0 : Int) <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best)) (PreH37 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((k - x) + (0 : Int)) q)) ”

noncomputable def check_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (((k - x) + add) <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (R_2 <= 9223372036854775807)) (PreH10 : (old_best >= (-9223372036854775808))) (PreH11 : (add >= (-9223372036854775808))) (PreH12 : (k >= (-9223372036854775808))) (PreH13 : (x >= (-9223372036854775808))) (PreH14 : (n >= (-9223372036854775808))) (PreH15 : (q >= (-9223372036854775808))) (PreH16 : (((k - x) + add) >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (add = (0 : Int))) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n))) (PreH29 : ((0 : Int) <= q)) (PreH30 : (q <= (k - 1))) (PreH31 : (QuotientBlock k L R_2 q)) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : ((0 : Int) <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best)) (PreH37 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (L))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((k - x) + (0 : Int)) q) <= 1000000000000) ”

noncomputable def check_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (add = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n))) (PreH11 : ((0 : Int) <= q)) (PreH12 : (q <= (k - 1))) (PreH13 : (QuotientBlock k L R_2 q)) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : ((0 : Int) <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best)) (PreH19 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= R_2) ” &&
  “ (R_2 <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((k - x) + add) q)) ” &&
  “ ((Z.quot ((k - x) + add) q) <= 1000000000000) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_2_pure (programVariables := programVariables) -> check_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def check_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= 1000000000000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000000000) ” &&
  “ (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH2 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH3 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= L) ” &&
  “ (L <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval_2) ” &&
  “ (retval_2 <= 1000000000000) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH2 : (add = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n))) (PreH12 : ((0 : Int) <= q)) (PreH13 : (q <= (k - 1))) (PreH14 : (QuotientBlock k L R_2 q)) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : ((0 : Int) <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best)) (PreH20 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= 1000000000000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000000000) ” &&
  “ (MinResult R_2 (Z.quot ((k - x) + add) q) retval) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH2 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH3 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= L) ” &&
  “ (L <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval_2) ” &&
  “ (retval_2 <= 1000000000000) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot ((k - x) + add) q) retval) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= 1000000000000) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1000000000000) ” &&
  “ (MaxResult L retval_2 retval_3) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH2 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH3 : (MaxResult L retval_2 retval_3)) (PreH4 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH5 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH6 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (retval_3 <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval_3) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_3 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_3 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH24 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH25 : (MaxResult L retval_2 retval_3)) (PreH26 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH27 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH28 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH29 : (add ≠ (0 : Int))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n))) (PreH39 : ((0 : Int) <= q)) (PreH40 : (q <= (k - 1))) (PreH41 : (QuotientBlock k L R_2 q)) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : ((0 : Int) <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best)) (PreH47 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval_3) ” &&
  “ (retval_3 <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_3 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_3 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH24 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH25 : (MaxResult L retval_2 retval_3)) (PreH26 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH27 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH28 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH29 : (add ≠ (0 : Int))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n))) (PreH39 : ((0 : Int) <= q)) (PreH40 : (q <= (k - 1))) (PreH41 : (QuotientBlock k L R_2 q)) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : ((0 : Int) <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best)) (PreH47 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval_3) ”

noncomputable def check_partial_solve_wit_8_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_3 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_3 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH24 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH25 : (MaxResult L retval_2 retval_3)) (PreH26 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH27 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH28 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH29 : (add ≠ (0 : Int))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n))) (PreH39 : ((0 : Int) <= q)) (PreH40 : (q <= (k - 1))) (PreH41 : (QuotientBlock k L R_2 q)) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : ((0 : Int) <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best)) (PreH47 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (retval_3 <= 1000000000000) ”

noncomputable def check_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH2 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH3 : (MaxResult L retval_2 retval_3)) (PreH4 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH5 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH6 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval_3) ” &&
  “ (retval_3 <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval_4) ” &&
  “ (retval_4 <= 1000000000000) ” &&
  “ (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval_4 * (q + 1))) ” &&
  “ (MaxResult L retval_2 retval_3) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_8_pure (programVariables := programVariables) -> check_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def check_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (MaxResult L retval_2 retval_3)) (PreH2 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH3 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH4 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH5 : (add = (0 : Int))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n))) (PreH15 : ((0 : Int) <= q)) (PreH16 : (q <= (k - 1))) (PreH17 : (QuotientBlock k L R_2 q)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : ((0 : Int) <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best)) (PreH23 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= 1000000000000) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1000000000000) ” &&
  “ (MaxResult L retval_2 retval_3) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot ((k - x) + add) q) retval) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH2 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH3 : (MaxResult L retval_2 retval_3)) (PreH4 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH5 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH6 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (retval_3 <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval_3) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_3 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_3 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH24 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH25 : (MaxResult L retval_2 retval_3)) (PreH26 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH27 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH28 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH29 : (add = (0 : Int))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n))) (PreH39 : ((0 : Int) <= q)) (PreH40 : (q <= (k - 1))) (PreH41 : (QuotientBlock k L R_2 q)) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : ((0 : Int) <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best)) (PreH47 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval_3) ” &&
  “ (retval_3 <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_3 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_3 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH24 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH25 : (MaxResult L retval_2 retval_3)) (PreH26 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH27 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH28 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH29 : (add = (0 : Int))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n))) (PreH39 : ((0 : Int) <= q)) (PreH40 : (q <= (k - 1))) (PreH41 : (QuotientBlock k L R_2 q)) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : ((0 : Int) <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best)) (PreH47 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval_3) ”

noncomputable def check_partial_solve_wit_10_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_3 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_3 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH24 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH25 : (MaxResult L retval_2 retval_3)) (PreH26 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH27 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH28 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH29 : (add = (0 : Int))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n))) (PreH39 : ((0 : Int) <= q)) (PreH40 : (q <= (k - 1))) (PreH41 : (QuotientBlock k L R_2 q)) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : ((0 : Int) <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best)) (PreH47 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_3))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (retval_3 <= 1000000000000) ”

noncomputable def check_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH2 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH3 : (MaxResult L retval_2 retval_3)) (PreH4 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH5 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH6 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval_3) ” &&
  “ (retval_3 <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval_4) ” &&
  “ (retval_4 <= 1000000000000) ” &&
  “ (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval_4 * (q + 1))) ” &&
  “ (MaxResult L retval_2 retval_3) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot ((k - x) + add) q) retval) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_10_pure (programVariables := programVariables) -> check_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def check_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (((k - x) + add) >= (0 : Int))) (PreH3 : (add = (0 : Int))) (PreH4 : (add = (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= 1000000000000) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1000000000000) ” &&
  “ (((k - x) + add) <= x) ” &&
  “ (((k - x) + add) >= (0 : Int)) ” &&
  “ (add = (0 : Int)) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q = (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH2 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH3 : (((k - x) + add) <= x)) (PreH4 : (((k - x) + add) >= (0 : Int))) (PreH5 : (add = (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= x)) (PreH10 : (x <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 100000000000)) (PreH13 : (n <= L)) (PreH14 : (L <= R_2)) (PreH15 : (R_2 <= (2 * n))) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= (k - 1))) (PreH18 : (QuotientBlock k L R_2 q)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : ((0 : Int) <= add)) (PreH22 : (add <= 1)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) (PreH24 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= L) ” &&
  “ (L <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval) ” &&
  “ (retval <= 1000000000000) ” &&
  “ (((retval - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval * (q + 1))) ” &&
  “ (((k - x) + add) <= x) ” &&
  “ (((k - x) + add) >= (0 : Int)) ” &&
  “ (add = (0 : Int)) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q = (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) ,
forall (PreH1 : (((k - x) + add) <= x)) (PreH2 : (add ≠ (0 : Int))) (PreH3 : (((k - x) + add) >= 1)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n))) (PreH14 : ((0 : Int) <= q)) (PreH15 : (q <= (k - 1))) (PreH16 : (QuotientBlock k L R_2 q)) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : ((0 : Int) <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best)) (PreH22 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= 1000000000000) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1000000000000) ” &&
  “ (((k - x) + add) <= x) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (((k - x) + add) >= 1) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q = (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH2 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH3 : (((k - x) + add) <= x)) (PreH4 : (add ≠ (0 : Int))) (PreH5 : (((k - x) + add) >= 1)) (PreH6 : (add ≠ (0 : Int))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= x)) (PreH10 : (x <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 100000000000)) (PreH13 : (n <= L)) (PreH14 : (L <= R_2)) (PreH15 : (R_2 <= (2 * n))) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= (k - 1))) (PreH18 : (QuotientBlock k L R_2 q)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : ((0 : Int) <= add)) (PreH22 : (add <= 1)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best)) (PreH24 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= L) ” &&
  “ (L <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval) ” &&
  “ (retval <= 1000000000000) ” &&
  “ (((retval - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval * (q + 1))) ” &&
  “ (((k - x) + add) <= x) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (((k - x) + add) >= 1) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q = (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_15_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) ” &&
  “ (retval <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH30 : (add ≠ (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval) ” &&
  “ (retval <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) ” &&
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_15_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH30 : (add ≠ (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval) ”

noncomputable def check_partial_solve_wit_15_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH30 : (add ≠ (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (retval <= 1000000000000) ”

noncomputable def check_partial_solve_wit_15_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH30 : (add ≠ (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) ”

noncomputable def check_partial_solve_wit_15_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH30 : (add ≠ (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) ”

noncomputable def check_partial_solve_wit_15_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval)) (PreH8 : (add ≠ (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval) ” &&
  “ (retval <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) ” &&
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) ” &&
  “ (MaxResult retval_3 retval_4 retval_5) ” &&
  “ (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval_4 * (q + 1))) ” &&
  “ (MaxResult L retval_2 retval_3) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot (((k - x) + add) - 1) q) retval) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_15_pure (programVariables := programVariables) -> check_partial_solve_wit_15_aux (programVariables := programVariables)

noncomputable def check_partial_solve_wit_16_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1)) <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1))) ” &&
  “ (retval <= 1000000000000) ” &&
  “ ((-1000000000000) <= retval) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH30 : (add = (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval) ” &&
  “ (retval <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1))) ” &&
  “ ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1)) <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_16_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH30 : (add = (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval) ”

noncomputable def check_partial_solve_wit_16_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH30 : (add = (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ (retval <= 1000000000000) ”

noncomputable def check_partial_solve_wit_16_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH30 : (add = (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1))) ”

noncomputable def check_partial_solve_wit_16_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (R_2 <= 9223372036854775807)) (PreH8 : (L <= 9223372036854775807)) (PreH9 : (((k - x) + add) <= 9223372036854775807)) (PreH10 : (retval_5 <= 9223372036854775807)) (PreH11 : (retval <= 9223372036854775807)) (PreH12 : (old_best >= (-9223372036854775808))) (PreH13 : (add >= (-9223372036854775808))) (PreH14 : (k >= (-9223372036854775808))) (PreH15 : (x >= (-9223372036854775808))) (PreH16 : (n >= (-9223372036854775808))) (PreH17 : (q >= (-9223372036854775808))) (PreH18 : (R_2 >= (-9223372036854775808))) (PreH19 : (L >= (-9223372036854775808))) (PreH20 : (((k - x) + add) >= (-9223372036854775808))) (PreH21 : (retval_5 >= (-9223372036854775808))) (PreH22 : (retval >= (-9223372036854775808))) (PreH23 : (MaxResult retval_3 retval_4 retval_5)) (PreH24 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH25 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH26 : (MaxResult L retval_2 retval_3)) (PreH27 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH28 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH29 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH30 : (add = (0 : Int))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n))) (PreH40 : ((0 : Int) <= q)) (PreH41 : (q <= (k - 1))) (PreH42 : (QuotientBlock k L R_2 q)) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : ((0 : Int) <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best)) (PreH48 : (q ≠ (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (retval))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_5))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1)) <= 1000000000000) ”

noncomputable def check_partial_solve_wit_16_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (MaxResult retval_3 retval_4 retval_5)) (PreH2 : (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval_4 * (q + 1)))) (PreH4 : (MaxResult L retval_2 retval_3)) (PreH5 : (((retval_2 - 1) * q) < (((k - x) + add) - x))) (PreH6 : ((((k - x) + add) - x) <= (retval_2 * q))) (PreH7 : (MinResult R_2 (Z.quot ((k - x) + add) q) retval)) (PreH8 : (add = (0 : Int))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : (QuotientBlock k L R_2 q)) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : ((0 : Int) <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best)) (PreH26 : (q ≠ (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= retval) ” &&
  “ (retval <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) ” &&
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) ” &&
  “ (MaxResult retval_3 retval_4 retval_5) ” &&
  “ (((retval_4 - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval_4 * (q + 1))) ” &&
  “ (MaxResult L retval_2 retval_3) ” &&
  “ (((retval_2 - 1) * q) < (((k - x) + add) - x)) ” &&
  “ ((((k - x) + add) - x) <= (retval_2 * q)) ” &&
  “ (MinResult R_2 (Z.quot ((k - x) + add) q) retval) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q ≠ (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_16_pure (programVariables := programVariables) -> check_partial_solve_wit_16_aux (programVariables := programVariables)

noncomputable def check_partial_solve_wit_17_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1))) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (L <= 9223372036854775807)) (PreH8 : (((k - x) + add) <= 9223372036854775807)) (PreH9 : (retval_2 <= 9223372036854775807)) (PreH10 : (R_2 <= 9223372036854775807)) (PreH11 : (old_best >= (-9223372036854775808))) (PreH12 : (add >= (-9223372036854775808))) (PreH13 : (k >= (-9223372036854775808))) (PreH14 : (x >= (-9223372036854775808))) (PreH15 : (n >= (-9223372036854775808))) (PreH16 : (q >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (((k - x) + add) >= (-9223372036854775808))) (PreH19 : (retval_2 >= (-9223372036854775808))) (PreH20 : (R_2 >= (-9223372036854775808))) (PreH21 : (MaxResult L retval retval_2)) (PreH22 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH23 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH24 : (((k - x) + add) <= x)) (PreH25 : (((k - x) + add) >= (0 : Int))) (PreH26 : (add = (0 : Int))) (PreH27 : (add = (0 : Int))) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n))) (PreH37 : ((0 : Int) <= q)) (PreH38 : (q <= (k - 1))) (PreH39 : (QuotientBlock k L R_2 q)) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : ((0 : Int) <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best)) (PreH45 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1))) ” &&
  “ ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_17_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (L <= 9223372036854775807)) (PreH8 : (((k - x) + add) <= 9223372036854775807)) (PreH9 : (retval_2 <= 9223372036854775807)) (PreH10 : (R_2 <= 9223372036854775807)) (PreH11 : (old_best >= (-9223372036854775808))) (PreH12 : (add >= (-9223372036854775808))) (PreH13 : (k >= (-9223372036854775808))) (PreH14 : (x >= (-9223372036854775808))) (PreH15 : (n >= (-9223372036854775808))) (PreH16 : (q >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (((k - x) + add) >= (-9223372036854775808))) (PreH19 : (retval_2 >= (-9223372036854775808))) (PreH20 : (R_2 >= (-9223372036854775808))) (PreH21 : (MaxResult L retval retval_2)) (PreH22 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH23 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH24 : (((k - x) + add) <= x)) (PreH25 : (((k - x) + add) >= (0 : Int))) (PreH26 : (add = (0 : Int))) (PreH27 : (add = (0 : Int))) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n))) (PreH37 : ((0 : Int) <= q)) (PreH38 : (q <= (k - 1))) (PreH39 : (QuotientBlock k L R_2 q)) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : ((0 : Int) <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best)) (PreH45 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1))) ”

noncomputable def check_partial_solve_wit_17_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (L <= 9223372036854775807)) (PreH8 : (((k - x) + add) <= 9223372036854775807)) (PreH9 : (retval_2 <= 9223372036854775807)) (PreH10 : (R_2 <= 9223372036854775807)) (PreH11 : (old_best >= (-9223372036854775808))) (PreH12 : (add >= (-9223372036854775808))) (PreH13 : (k >= (-9223372036854775808))) (PreH14 : (x >= (-9223372036854775808))) (PreH15 : (n >= (-9223372036854775808))) (PreH16 : (q >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (((k - x) + add) >= (-9223372036854775808))) (PreH19 : (retval_2 >= (-9223372036854775808))) (PreH20 : (R_2 >= (-9223372036854775808))) (PreH21 : (MaxResult L retval retval_2)) (PreH22 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH23 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH24 : (((k - x) + add) <= x)) (PreH25 : (((k - x) + add) >= (0 : Int))) (PreH26 : (add = (0 : Int))) (PreH27 : (add = (0 : Int))) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n))) (PreH37 : ((0 : Int) <= q)) (PreH38 : (q <= (k - 1))) (PreH39 : (QuotientBlock k L R_2 q)) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : ((0 : Int) <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best)) (PreH45 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) ”

noncomputable def check_partial_solve_wit_17_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (((k - x) + add) >= (0 : Int))) (PreH6 : (add = (0 : Int))) (PreH7 : (add = (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= R_2) ” &&
  “ (R_2 <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) ” &&
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) ” &&
  “ (MaxResult L retval retval_2) ” &&
  “ (((retval - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval * (q + 1))) ” &&
  “ (((k - x) + add) <= x) ” &&
  “ (((k - x) + add) >= (0 : Int)) ” &&
  “ (add = (0 : Int)) ” &&
  “ (add = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q = (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_17_pure (programVariables := programVariables) -> check_partial_solve_wit_17_aux (programVariables := programVariables)

noncomputable def check_partial_solve_wit_18_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1))) ”
) ∨
(
forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (L <= 9223372036854775807)) (PreH8 : (((k - x) + add) <= 9223372036854775807)) (PreH9 : (retval_2 <= 9223372036854775807)) (PreH10 : (R_2 <= 9223372036854775807)) (PreH11 : (old_best >= (-9223372036854775808))) (PreH12 : (add >= (-9223372036854775808))) (PreH13 : (k >= (-9223372036854775808))) (PreH14 : (x >= (-9223372036854775808))) (PreH15 : (n >= (-9223372036854775808))) (PreH16 : (q >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (((k - x) + add) >= (-9223372036854775808))) (PreH19 : (retval_2 >= (-9223372036854775808))) (PreH20 : (R_2 >= (-9223372036854775808))) (PreH21 : (MaxResult L retval retval_2)) (PreH22 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH23 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH24 : (((k - x) + add) <= x)) (PreH25 : (add ≠ (0 : Int))) (PreH26 : (((k - x) + add) >= 1)) (PreH27 : (add ≠ (0 : Int))) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n))) (PreH37 : ((0 : Int) <= q)) (PreH38 : (q <= (k - 1))) (PreH39 : (QuotientBlock k L R_2 q)) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : ((0 : Int) <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best)) (PreH45 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1))) ” &&
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) ”
)

noncomputable def check_partial_solve_wit_18_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (L <= 9223372036854775807)) (PreH8 : (((k - x) + add) <= 9223372036854775807)) (PreH9 : (retval_2 <= 9223372036854775807)) (PreH10 : (R_2 <= 9223372036854775807)) (PreH11 : (old_best >= (-9223372036854775808))) (PreH12 : (add >= (-9223372036854775808))) (PreH13 : (k >= (-9223372036854775808))) (PreH14 : (x >= (-9223372036854775808))) (PreH15 : (n >= (-9223372036854775808))) (PreH16 : (q >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (((k - x) + add) >= (-9223372036854775808))) (PreH19 : (retval_2 >= (-9223372036854775808))) (PreH20 : (R_2 >= (-9223372036854775808))) (PreH21 : (MaxResult L retval retval_2)) (PreH22 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH23 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH24 : (((k - x) + add) <= x)) (PreH25 : (add ≠ (0 : Int))) (PreH26 : (((k - x) + add) >= 1)) (PreH27 : (add ≠ (0 : Int))) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n))) (PreH37 : ((0 : Int) <= q)) (PreH38 : (q <= (k - 1))) (PreH39 : (QuotientBlock k L R_2 q)) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : ((0 : Int) <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best)) (PreH45 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1))) ”

noncomputable def check_partial_solve_wit_18_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (old_best <= 9223372036854775807)) (PreH2 : (add <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (n <= 9223372036854775807)) (PreH6 : (q <= 9223372036854775807)) (PreH7 : (L <= 9223372036854775807)) (PreH8 : (((k - x) + add) <= 9223372036854775807)) (PreH9 : (retval_2 <= 9223372036854775807)) (PreH10 : (R_2 <= 9223372036854775807)) (PreH11 : (old_best >= (-9223372036854775808))) (PreH12 : (add >= (-9223372036854775808))) (PreH13 : (k >= (-9223372036854775808))) (PreH14 : (x >= (-9223372036854775808))) (PreH15 : (n >= (-9223372036854775808))) (PreH16 : (q >= (-9223372036854775808))) (PreH17 : (L >= (-9223372036854775808))) (PreH18 : (((k - x) + add) >= (-9223372036854775808))) (PreH19 : (retval_2 >= (-9223372036854775808))) (PreH20 : (R_2 >= (-9223372036854775808))) (PreH21 : (MaxResult L retval retval_2)) (PreH22 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH23 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH24 : (((k - x) + add) <= x)) (PreH25 : (add ≠ (0 : Int))) (PreH26 : (((k - x) + add) >= 1)) (PreH27 : (add ≠ (0 : Int))) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n))) (PreH37 : ((0 : Int) <= q)) (PreH38 : (q <= (k - 1))) (PreH39 : (QuotientBlock k L R_2 q)) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : ((0 : Int) <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best)) (PreH45 : (q = (0 : Int))) ,
  ((( &( "hi" ) )) # Int64 |-> (R_2))
  ** ((( &( "lo" ) )) # Int64 |-> (retval_2))
  ** ((( &( "c" ) )) # Int64 |-> (((k - x) + add)))
  ** ((( &( "L" ) )) # Int64 |-> (L))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "add" ) )) # Int64 |-> (add))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((best) # Int64 |-> (old_best))
|--
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) ”

noncomputable def check_partial_solve_wit_18_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (old_best : Int) (L : Int) (R_2 : Int) (q : Int) (n : Int) (x : Int) (k : Int) (add : Int) (best : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (MaxResult L retval retval_2)) (PreH2 : (((retval - 1) * (q + 1)) < (((k - x) + add) + n))) (PreH3 : ((((k - x) + add) + n) <= (retval * (q + 1)))) (PreH4 : (((k - x) + add) <= x)) (PreH5 : (add ≠ (0 : Int))) (PreH6 : (((k - x) + add) >= 1)) (PreH7 : (add ≠ (0 : Int))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k L R_2 q)) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : ((0 : Int) <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best)) (PreH25 : (q = (0 : Int))) ,
  ((best) # Int64 |-> (old_best))
|--
  “ ((-1000000000000) <= R_2) ” &&
  “ (R_2 <= 1000000000000) ” &&
  “ ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) ” &&
  “ ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) ” &&
  “ (MaxResult L retval retval_2) ” &&
  “ (((retval - 1) * (q + 1)) < (((k - x) + add) + n)) ” &&
  “ ((((k - x) + add) + n) <= (retval * (q + 1))) ” &&
  “ (((k - x) + add) <= x) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (((k - x) + add) >= 1) ” &&
  “ (add ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k L R_2 q) ” &&
  “ ((-1) <= old_best) ” &&
  “ (old_best <= n) ” &&
  “ ((0 : Int) <= add) ” &&
  “ (add <= 1) ” &&
  “ (CandySearchBlock n x k L R_2 add old_best) ” &&
  “ (q = (0 : Int)) ”
  &&  ((best) # Int64 |-> (old_best))

noncomputable def check_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  check_partial_solve_wit_18_pure (programVariables := programVariables) -> check_partial_solve_wit_18_aux (programVariables := programVariables)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "best" ) )) # Int64 |->_)
  ** ((( &( "z" ) )) # Int64 |-> ((k - 1)))
  ** ((( &( "x" ) )) # Int64 |-> (((Z.rem ((r - l) + n) n) + 1)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "best" ) )) # Int64 |->_)
  ** ((( &( "z" ) )) # Int64 |-> ((k - 1)))
  ** ((( &( "x" ) )) # Int64 |-> (((Z.rem ((r - l) + n) n) + 1)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "z" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int64 |-> (((Z.rem ((r - l) + n) n) + 1)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ ((k - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "z" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int64 |-> (((Z.rem ((r - l) + n) n) + 1)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (((Z.rem ((r - l) + n) n) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((r - l) + n) n) + 1)) ”
) ∨
(
forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (((Z.rem ((r - l) + n) n) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((r - l) + n) n) + 1)) ”
)

noncomputable def solver_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (((Z.rem ((r - l) + n) n) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((r - l) + n) n) + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ ((((r - l) + n) ≠ (-9223372036854775808)) ∨ (n ≠ (-1))) ” &&
  “ (n ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (((r - l) + n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((r - l) + n)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ ((r - l) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r - l)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH2 : (z = (k - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= (2 * n))) (PreH15 : ((-1) <= best)) (PreH16 : (best <= n)) (PreH17 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH2 : (z = (k - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= (2 * n))) (PreH15 : ((-1) <= best)) (PreH16 : (best <= n)) (PreH17 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : (cur > (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= (2 * n))) (PreH16 : ((-1) <= best)) (PreH17 : (best <= n)) (PreH18 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z cur) ≠ (0 : Int))) (PreH2 : (cur <= (2 * n))) (PreH3 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH4 : (z = (k - 1))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |->_)
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((z ≠ (-9223372036854775808)) ∨ ((Z.quot z cur) ≠ (-1))) ” &&
  “ ((Z.quot z cur) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z cur) = (0 : Int))) (PreH2 : (cur <= (2 * n))) (PreH3 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH4 : (z = (k - 1))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |->_)
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z cur) = (0 : Int))) (PreH2 : (cur <= (2 * n))) (PreH3 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH4 : (z = (k - 1))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |->_)
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : (cur <= (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= (2 * n))) (PreH16 : ((-1) <= best)) (PreH17 : (best <= n)) (PreH18 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "q" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((z ≠ (-9223372036854775808)) ∨ (cur ≠ (-1))) ” &&
  “ (cur ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z cur) = (0 : Int))) (PreH2 : (cur <= (2 * n))) (PreH3 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH4 : (z = (k - 1))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |-> ((2 * n)))
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z cur) ≠ (0 : Int))) (PreH2 : (cur <= (2 * n))) (PreH3 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH4 : (z = (k - 1))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |-> ((Z.quot z (Z.quot z cur))))
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z cur) ≠ (0 : Int))) (PreH2 : (cur <= (2 * n))) (PreH3 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH4 : (z = (k - 1))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |-> ((Z.quot z (Z.quot z cur))))
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z cur) = (0 : Int))) (PreH2 : (cur <= (2 * n))) (PreH3 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH4 : (z = (k - 1))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |-> ((2 * n)))
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((2 * n) > (2 * n))) (PreH2 : ((Z.quot z cur) = (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |-> ((2 * n)))
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ False ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |-> ((Z.quot z (Z.quot z cur))))
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  ((( &( "R" ) )) # Int64 |-> ((Z.quot z (Z.quot z cur))))
  ** ((( &( "q" ) )) # Int64 |-> ((Z.quot z cur)))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (q : Int) (cur : Int) (R_2 : Int) (best : Int) ,
forall (PreH1 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH2 : (z = (k - 1))) (PreH3 : (q = (Z.quot z cur))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k cur R_2 q)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchBlock n x k cur R_2 (0 : Int) best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (q : Int) (cur : Int) (R_2 : Int) (best : Int) (new_best : Int) ,
forall (PreH1 : ((-1) <= new_best)) (PreH2 : (new_best <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 ((0 : Int) + 1) new_best)) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (q = (Z.quot z cur))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (1 <= l)) (PreH12 : (l <= n)) (PreH13 : (1 <= r)) (PreH14 : (r <= n)) (PreH15 : (1 <= x)) (PreH16 : (x <= n)) (PreH17 : (n <= cur)) (PreH18 : (cur <= R_2)) (PreH19 : (R_2 <= (2 * n))) (PreH20 : ((0 : Int) <= q)) (PreH21 : (q <= (k - 1))) (PreH22 : (QuotientBlock k cur R_2 q)) (PreH23 : ((-1) <= best)) (PreH24 : (best <= n)) (PreH25 : (CandySearchBlock n x k cur R_2 (0 : Int) best)) ,
  ((( &( "best" ) )) # Int64 |-> (new_best))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH2 : (z = (k - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= R_2)) (PreH15 : (R_2 <= (2 * n))) (PreH16 : (q = (Z.quot z cur))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : ((-1) <= best)) (PreH20 : (best <= n)) (PreH21 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((2 * n) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * n)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH2 : (z = (k - 1))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= R_2)) (PreH15 : (R_2 <= (2 * n))) (PreH16 : (q = (Z.quot z cur))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : ((-1) <= best)) (PreH20 : (best <= n)) (PreH21 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (R_2 ≠ (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : (q = (Z.quot z cur))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((R_2 + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (R_2 + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (R_2 ≠ (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : (q = (Z.quot z cur))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "z" ) )) # Int64 |-> (z))
  ** ((( &( "cur" ) )) # Int64 |-> (cur))
  ** ((( &( "R" ) )) # Int64 |-> (R_2))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  TT && emp 
|--
  “ (((Z.rem ((r - l) + n) n) + 1) = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ ((k - 1) = (k - 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (((Z.rem ((r - l) + n) n) + 1) <= n) ” &&
  “ (n <= n) ” &&
  “ (n <= (2 * n)) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= n) ” &&
  “ (CandySearchPrefix n ((Z.rem ((r - l) + n) n) + 1) k n (-1)) ”
  &&  emp
) ∨
(
forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  TT && emp 
|--
  “ (CandySearchPrefix n ((Z.rem ((r - l) + n) n) + 1) k n (-1)) ” &&
  “ (((Z.rem ((r - l) + n) n) + 1) <= n) ” &&
  “ (1 <= ((Z.rem ((r - l) + n) n) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  (CandySearchPrefix n ((Z.rem ((r - l) + n) n) + 1) k n (-1))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  (((Z.rem ((r - l) + n) n) + 1) <= n)

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) ,
  (1 <= ((Z.rem ((r - l) + n) n) + 1))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  TT && emp 
|--
  “ (x = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (z = (k - 1)) ” &&
  “ ((Z.quot z cur) = (Z.quot z cur)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (n <= cur) ” &&
  “ (cur <= (2 * n)) ” &&
  “ ((2 * n) <= (2 * n)) ” &&
  “ ((0 : Int) <= (Z.quot z cur)) ” &&
  “ ((Z.quot z cur) <= (k - 1)) ” &&
  “ (QuotientBlock k cur (2 * n) (Z.quot z cur)) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= n) ” &&
  “ (CandySearchBlock n x k cur (2 * n) (0 : Int) best) ”
  &&  emp
) ∨
(
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  TT && emp 
|--
  “ (CandySearchBlock n ((Z.rem ((r - l) + n) n) + 1) k cur (2 * n) (0 : Int) best) ” &&
  “ (QuotientBlock k cur (2 * n) (Z.quot (k - 1) cur)) ” &&
  “ ((Z.quot (k - 1) cur) <= (k - 1)) ” &&
  “ ((0 : Int) <= (Z.quot (k - 1) cur)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  (CandySearchBlock n ((Z.rem ((r - l) + n) n) + 1) k cur (2 * n) (0 : Int) best)

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  (QuotientBlock k cur (2 * n) (Z.quot (k - 1) cur))

noncomputable def solver_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  ((Z.quot (k - 1) cur) <= (k - 1))

noncomputable def solver_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) > (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  ((0 : Int) <= (Z.quot (k - 1) cur))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) <= (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  TT && emp 
|--
  “ (x = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (z = (k - 1)) ” &&
  “ ((Z.quot z cur) = (Z.quot z cur)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (n <= cur) ” &&
  “ (cur <= (Z.quot z (Z.quot z cur))) ” &&
  “ ((Z.quot z (Z.quot z cur)) <= (2 * n)) ” &&
  “ ((0 : Int) <= (Z.quot z cur)) ” &&
  “ ((Z.quot z cur) <= (k - 1)) ” &&
  “ (QuotientBlock k cur (Z.quot z (Z.quot z cur)) (Z.quot z cur)) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= n) ” &&
  “ (CandySearchBlock n x k cur (Z.quot z (Z.quot z cur)) (0 : Int) best) ”
  &&  emp
) ∨
(
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) <= (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  TT && emp 
|--
  “ (CandySearchBlock n ((Z.rem ((r - l) + n) n) + 1) k cur (Z.quot (k - 1) (Z.quot (k - 1) cur)) (0 : Int) best) ” &&
  “ (QuotientBlock k cur (Z.quot (k - 1) (Z.quot (k - 1) cur)) (Z.quot (k - 1) cur)) ” &&
  “ ((Z.quot (k - 1) cur) <= (k - 1)) ” &&
  “ ((0 : Int) <= (Z.quot (k - 1) cur)) ” &&
  “ (cur <= (Z.quot (k - 1) (Z.quot (k - 1) cur))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) <= (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  (CandySearchBlock n ((Z.rem ((r - l) + n) n) + 1) k cur (Z.quot (k - 1) (Z.quot (k - 1) cur)) (0 : Int) best)

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) <= (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  (QuotientBlock k cur (Z.quot (k - 1) (Z.quot (k - 1) cur)) (Z.quot (k - 1) cur))

noncomputable def solver_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) <= (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  ((Z.quot (k - 1) cur) <= (k - 1))

noncomputable def solver_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) <= (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  ((0 : Int) <= (Z.quot (k - 1) cur))

noncomputable def solver_entail_wit_2_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((Z.quot z (Z.quot z cur)) <= (2 * n))) (PreH2 : ((Z.quot z cur) ≠ (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  (cur <= (Z.quot (k - 1) (Z.quot (k - 1) cur)))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((2 * n) <= (2 * n))) (PreH2 : ((Z.quot z cur) = (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  TT && emp 
|--
  “ (x = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (z = (k - 1)) ” &&
  “ ((Z.quot z cur) = (Z.quot z cur)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (n <= cur) ” &&
  “ (cur <= (2 * n)) ” &&
  “ ((2 * n) <= (2 * n)) ” &&
  “ ((0 : Int) <= (Z.quot z cur)) ” &&
  “ ((Z.quot z cur) <= (k - 1)) ” &&
  “ (QuotientBlock k cur (2 * n) (Z.quot z cur)) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= n) ” &&
  “ (CandySearchBlock n x k cur (2 * n) (0 : Int) best) ”
  &&  emp
) ∨
(
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((2 * n) <= (2 * n))) (PreH2 : ((Z.quot z cur) = (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  TT && emp 
|--
  “ (CandySearchBlock n ((Z.rem ((r - l) + n) n) + 1) k cur (2 * n) (0 : Int) best) ” &&
  “ (QuotientBlock k cur (2 * n) (Z.quot (k - 1) cur)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((2 * n) <= (2 * n))) (PreH2 : ((Z.quot z cur) = (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  (CandySearchBlock n ((Z.rem ((r - l) + n) n) + 1) k cur (2 * n) (0 : Int) best)

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (best : Int) ,
forall (PreH1 : ((2 * n) <= (2 * n))) (PreH2 : ((Z.quot z cur) = (0 : Int))) (PreH3 : (cur <= (2 * n))) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best)) ,
  (QuotientBlock k cur (2 * n) (Z.quot (k - 1) cur))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (q : Int) (cur : Int) (R_2 : Int) (best : Int) (new_best : Int) (new_best_2 : Int) ,
forall (PreH1 : ((-1) <= new_best_2)) (PreH2 : (new_best_2 <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (1 + 1) new_best_2)) (PreH4 : ((-1) <= new_best)) (PreH5 : (new_best <= n)) (PreH6 : (CandySearchBlock n x k cur R_2 ((0 : Int) + 1) new_best)) (PreH7 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH8 : (z = (k - 1))) (PreH9 : (q = (Z.quot z cur))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (1 <= l)) (PreH15 : (l <= n)) (PreH16 : (1 <= r)) (PreH17 : (r <= n)) (PreH18 : (1 <= x)) (PreH19 : (x <= n)) (PreH20 : (n <= cur)) (PreH21 : (cur <= R_2)) (PreH22 : (R_2 <= (2 * n))) (PreH23 : ((0 : Int) <= q)) (PreH24 : (q <= (k - 1))) (PreH25 : (QuotientBlock k cur R_2 q)) (PreH26 : ((-1) <= best)) (PreH27 : (best <= n)) (PreH28 : (CandySearchBlock n x k cur R_2 (0 : Int) best)) ,
  TT && emp 
|--
  “ (x = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (z = (k - 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (n <= cur) ” &&
  “ (cur <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ (q = (Z.quot z cur)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ ((-1) <= new_best_2) ” &&
  “ (new_best_2 <= n) ” &&
  “ (CandySearchPrefix n x k (R_2 + 1) new_best_2) ”
  &&  emp
) ∨
(
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (q : Int) (cur : Int) (R_2 : Int) (best : Int) (new_best : Int) (new_best_2 : Int) ,
forall (PreH1 : ((-1) <= new_best_2)) (PreH2 : (new_best_2 <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (1 + 1) new_best_2)) (PreH4 : ((-1) <= new_best)) (PreH5 : (new_best <= n)) (PreH6 : (CandySearchBlock n x k cur R_2 ((0 : Int) + 1) new_best)) (PreH7 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH8 : (z = (k - 1))) (PreH9 : (q = (Z.quot z cur))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (1 <= l)) (PreH15 : (l <= n)) (PreH16 : (1 <= r)) (PreH17 : (r <= n)) (PreH18 : (1 <= x)) (PreH19 : (x <= n)) (PreH20 : (n <= cur)) (PreH21 : (cur <= R_2)) (PreH22 : (R_2 <= (2 * n))) (PreH23 : ((0 : Int) <= q)) (PreH24 : (q <= (k - 1))) (PreH25 : (QuotientBlock k cur R_2 q)) (PreH26 : ((-1) <= best)) (PreH27 : (best <= n)) (PreH28 : (CandySearchBlock n x k cur R_2 (0 : Int) best)) ,
  TT && emp 
|--
  “ (CandySearchPrefix n ((Z.rem ((r - l) + n) n) + 1) k (R_2 + 1) new_best_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (q : Int) (cur : Int) (R_2 : Int) (best : Int) (new_best : Int) (new_best_2 : Int) ,
forall (PreH1 : ((-1) <= new_best_2)) (PreH2 : (new_best_2 <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (1 + 1) new_best_2)) (PreH4 : ((-1) <= new_best)) (PreH5 : (new_best <= n)) (PreH6 : (CandySearchBlock n x k cur R_2 ((0 : Int) + 1) new_best)) (PreH7 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH8 : (z = (k - 1))) (PreH9 : (q = (Z.quot z cur))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (1 <= l)) (PreH15 : (l <= n)) (PreH16 : (1 <= r)) (PreH17 : (r <= n)) (PreH18 : (1 <= x)) (PreH19 : (x <= n)) (PreH20 : (n <= cur)) (PreH21 : (cur <= R_2)) (PreH22 : (R_2 <= (2 * n))) (PreH23 : ((0 : Int) <= q)) (PreH24 : (q <= (k - 1))) (PreH25 : (QuotientBlock k cur R_2 q)) (PreH26 : ((-1) <= best)) (PreH27 : (best <= n)) (PreH28 : (CandySearchBlock n x k cur R_2 (0 : Int) best)) ,
  (CandySearchPrefix n ((Z.rem ((r - l) + n) n) + 1) k (R_2 + 1) new_best_2)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (R_2 ≠ (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : (q = (Z.quot z cur))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  TT && emp 
|--
  “ (x = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (z = (k - 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (n <= (R_2 + 1)) ” &&
  “ ((R_2 + 1) <= (2 * n)) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= n) ” &&
  “ (CandySearchPrefix n x k (R_2 + 1) best) ”
  &&  emp

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (R_2 = (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : (q = (Z.quot z cur))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.Spec  n l r k best) ”
  &&  emp
) ∨
(
forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (R_2 = (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : (q = (Z.quot z cur))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.Spec  n l r k best) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (cur : Int) (R_2 : Int) (q : Int) (best : Int) ,
forall (PreH1 : (R_2 = (2 * n))) (PreH2 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH3 : (z = (k - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : (q = (Z.quot z cur))) (PreH18 : ((0 : Int) <= q)) (PreH19 : (q <= (k - 1))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1) best)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.Spec  n l r k best)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (q : Int) (cur : Int) (R_2 : Int) (best : Int) ,
forall (PreH1 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH2 : (z = (k - 1))) (PreH3 : (q = (Z.quot z cur))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n))) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= (k - 1))) (PreH19 : (QuotientBlock k cur R_2 q)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchBlock n x k cur R_2 (0 : Int) best)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= cur) ” &&
  “ (cur <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k cur R_2 q) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (CandySearchBlock n x k cur R_2 (0 : Int) best) ” &&
  “ (x = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (z = (k - 1)) ” &&
  “ (q = (Z.quot z cur)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (n <= cur) ” &&
  “ (cur <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k cur R_2 q) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= n) ” &&
  “ (CandySearchBlock n x k cur R_2 (0 : Int) best) ”
  &&  emp

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : Int) (r : Int) (k : Int) (x : Int) (z : Int) (q : Int) (cur : Int) (R_2 : Int) (best : Int) (new_best : Int) ,
forall (PreH1 : ((-1) <= new_best)) (PreH2 : (new_best <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 ((0 : Int) + 1) new_best)) (PreH4 : (x = ((Z.rem ((r - l) + n) n) + 1))) (PreH5 : (z = (k - 1))) (PreH6 : (q = (Z.quot z cur))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (1 <= l)) (PreH12 : (l <= n)) (PreH13 : (1 <= r)) (PreH14 : (r <= n)) (PreH15 : (1 <= x)) (PreH16 : (x <= n)) (PreH17 : (n <= cur)) (PreH18 : (cur <= R_2)) (PreH19 : (R_2 <= (2 * n))) (PreH20 : ((0 : Int) <= q)) (PreH21 : (q <= (k - 1))) (PreH22 : (QuotientBlock k cur R_2 q)) (PreH23 : ((-1) <= best)) (PreH24 : (best <= n)) (PreH25 : (CandySearchBlock n x k cur R_2 (0 : Int) best)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (n <= cur) ” &&
  “ (cur <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k cur R_2 q) ” &&
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ (CandySearchBlock n x k cur R_2 1 new_best) ” &&
  “ ((-1) <= new_best) ” &&
  “ (new_best <= n) ” &&
  “ (CandySearchBlock n x k cur R_2 ((0 : Int) + 1) new_best) ” &&
  “ (x = ((Z.rem ((r - l) + n) n) + 1)) ” &&
  “ (z = (k - 1)) ” &&
  “ (q = (Z.quot z cur)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000000000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= n) ” &&
  “ (1 <= r) ” &&
  “ (r <= n) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (n <= cur) ” &&
  “ (cur <= R_2) ” &&
  “ (R_2 <= (2 * n)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (k - 1)) ” &&
  “ (QuotientBlock k cur R_2 q) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= n) ” &&
  “ (CandySearchBlock n x k cur R_2 (0 : Int) best) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_ceildiv_safety_wit_1 : ceildiv_safety_wit_1 (programVariables := programVariables)
  proof_of_ceildiv_safety_wit_2 : ceildiv_safety_wit_2 (programVariables := programVariables)
  proof_of_ceildiv_safety_wit_3 : ceildiv_safety_wit_3 (programVariables := programVariables)
  proof_of_ceildiv_safety_wit_4 : ceildiv_safety_wit_4 (programVariables := programVariables)
  proof_of_ceildiv_safety_wit_5 : ceildiv_safety_wit_5 (programVariables := programVariables)
  proof_of_ceildiv_safety_wit_6 : ceildiv_safety_wit_6 (programVariables := programVariables)
  proof_of_check_safety_wit_1 : check_safety_wit_1 (programVariables := programVariables)
  proof_of_check_safety_wit_2 : check_safety_wit_2 (programVariables := programVariables)
  proof_of_check_safety_wit_3 : check_safety_wit_3 (programVariables := programVariables)
  proof_of_check_safety_wit_4 : check_safety_wit_4 (programVariables := programVariables)
  proof_of_check_safety_wit_5 : check_safety_wit_5 (programVariables := programVariables)
  proof_of_check_safety_wit_6 : check_safety_wit_6 (programVariables := programVariables)
  proof_of_check_safety_wit_7 : check_safety_wit_7 (programVariables := programVariables)
  proof_of_check_safety_wit_8 : check_safety_wit_8 (programVariables := programVariables)
  proof_of_check_safety_wit_9 : check_safety_wit_9 (programVariables := programVariables)
  proof_of_check_safety_wit_10 : check_safety_wit_10 (programVariables := programVariables)
  proof_of_check_safety_wit_11 : check_safety_wit_11 (programVariables := programVariables)
  proof_of_check_safety_wit_12 : check_safety_wit_12 (programVariables := programVariables)
  proof_of_check_safety_wit_13 : check_safety_wit_13 (programVariables := programVariables)
  proof_of_check_safety_wit_14 : check_safety_wit_14 (programVariables := programVariables)
  proof_of_check_safety_wit_15 : check_safety_wit_15 (programVariables := programVariables)
  proof_of_check_safety_wit_16 : check_safety_wit_16 (programVariables := programVariables)
  proof_of_check_safety_wit_17 : check_safety_wit_17 (programVariables := programVariables)
  proof_of_check_safety_wit_18 : check_safety_wit_18 (programVariables := programVariables)
  proof_of_check_safety_wit_19 : check_safety_wit_19 (programVariables := programVariables)
  proof_of_check_safety_wit_20 : check_safety_wit_20 (programVariables := programVariables)
  proof_of_check_safety_wit_21 : check_safety_wit_21 (programVariables := programVariables)
  proof_of_check_safety_wit_22 : check_safety_wit_22 (programVariables := programVariables)
  proof_of_check_safety_wit_23 : check_safety_wit_23 (programVariables := programVariables)
  proof_of_check_safety_wit_24 : check_safety_wit_24 (programVariables := programVariables)
  proof_of_check_safety_wit_25 : check_safety_wit_25 (programVariables := programVariables)
  proof_of_check_safety_wit_26 : check_safety_wit_26 (programVariables := programVariables)
  proof_of_check_safety_wit_27 : check_safety_wit_27 (programVariables := programVariables)
  proof_of_check_safety_wit_28 : check_safety_wit_28 (programVariables := programVariables)
  proof_of_check_safety_wit_29 : check_safety_wit_29 (programVariables := programVariables)
  proof_of_check_safety_wit_30 : check_safety_wit_30 (programVariables := programVariables)
  proof_of_check_safety_wit_31 : check_safety_wit_31 (programVariables := programVariables)
  proof_of_check_safety_wit_32 : check_safety_wit_32 (programVariables := programVariables)
  proof_of_check_safety_wit_33 : check_safety_wit_33 (programVariables := programVariables)
  proof_of_check_safety_wit_34 : check_safety_wit_34 (programVariables := programVariables)
  proof_of_check_safety_wit_35 : check_safety_wit_35 (programVariables := programVariables)
  proof_of_check_safety_wit_36 : check_safety_wit_36 (programVariables := programVariables)
  proof_of_check_safety_wit_37 : check_safety_wit_37 (programVariables := programVariables)
  proof_of_check_safety_wit_38 : check_safety_wit_38 (programVariables := programVariables)
  proof_of_check_safety_wit_39 : check_safety_wit_39 (programVariables := programVariables)
  proof_of_check_safety_wit_40 : check_safety_wit_40 (programVariables := programVariables)
  proof_of_check_safety_wit_41 : check_safety_wit_41 (programVariables := programVariables)
  proof_of_check_safety_wit_42 : check_safety_wit_42 (programVariables := programVariables)
  proof_of_check_safety_wit_43 : check_safety_wit_43 (programVariables := programVariables)
  proof_of_check_safety_wit_44 : check_safety_wit_44 (programVariables := programVariables)
  proof_of_check_safety_wit_45 : check_safety_wit_45 (programVariables := programVariables)
  proof_of_check_safety_wit_46 : check_safety_wit_46 (programVariables := programVariables)
  proof_of_check_safety_wit_47 : check_safety_wit_47 (programVariables := programVariables)
  proof_of_check_safety_wit_48 : check_safety_wit_48 (programVariables := programVariables)
  proof_of_check_safety_wit_49 : check_safety_wit_49 (programVariables := programVariables)
  proof_of_check_safety_wit_50 : check_safety_wit_50 (programVariables := programVariables)
  proof_of_check_safety_wit_51 : check_safety_wit_51 (programVariables := programVariables)
  proof_of_check_safety_wit_52 : check_safety_wit_52 (programVariables := programVariables)
  proof_of_check_safety_wit_53 : check_safety_wit_53 (programVariables := programVariables)
  proof_of_check_safety_wit_54 : check_safety_wit_54 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_1 : check_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_2 : check_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_3 : check_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_4 : check_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_5 : check_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_6 : check_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_7 : check_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_8 : check_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_9 : check_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_10 : check_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_11 : check_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_12 : check_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_13 : check_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_14 : check_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_15 : check_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_16 : check_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_17 : check_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_18 : check_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_maxll_return_wit_1 : maxll_return_wit_1 (programVariables := programVariables)
  proof_of_maxll_return_wit_2 : maxll_return_wit_2 (programVariables := programVariables)
  proof_of_minll_return_wit_1 : minll_return_wit_1 (programVariables := programVariables)
  proof_of_minll_return_wit_2 : minll_return_wit_2 (programVariables := programVariables)
  proof_of_ceildiv_return_wit_1 : ceildiv_return_wit_1 (programVariables := programVariables)
  proof_of_ceildiv_return_wit_2 : ceildiv_return_wit_2 (programVariables := programVariables)
  proof_of_check_entail_wit_1_1 : check_entail_wit_1_1 (programVariables := programVariables)
  proof_of_check_entail_wit_1_2 : check_entail_wit_1_2 (programVariables := programVariables)
  proof_of_check_entail_wit_1_3 : check_entail_wit_1_3 (programVariables := programVariables)
  proof_of_check_entail_wit_1_4 : check_entail_wit_1_4 (programVariables := programVariables)
  proof_of_check_return_wit_1 : check_return_wit_1 (programVariables := programVariables)
  proof_of_check_return_wit_2 : check_return_wit_2 (programVariables := programVariables)
  proof_of_check_return_wit_3 : check_return_wit_3 (programVariables := programVariables)
  proof_of_check_return_wit_4 : check_return_wit_4 (programVariables := programVariables)
  proof_of_check_return_wit_5 : check_return_wit_5 (programVariables := programVariables)
  proof_of_check_return_wit_6 : check_return_wit_6 (programVariables := programVariables)
  proof_of_check_return_wit_7 : check_return_wit_7 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_1_pure : check_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_check_partial_solve_wit_2_pure : check_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_check_partial_solve_wit_8_pure : check_partial_solve_wit_8_pure (programVariables := programVariables)
  proof_of_check_partial_solve_wit_10_pure : check_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_check_partial_solve_wit_15_pure : check_partial_solve_wit_15_pure (programVariables := programVariables)
  proof_of_check_partial_solve_wit_16_pure : check_partial_solve_wit_16_pure (programVariables := programVariables)
  proof_of_check_partial_solve_wit_17_pure : check_partial_solve_wit_17_pure (programVariables := programVariables)
  proof_of_check_partial_solve_wit_18_pure : check_partial_solve_wit_18_pure (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal
