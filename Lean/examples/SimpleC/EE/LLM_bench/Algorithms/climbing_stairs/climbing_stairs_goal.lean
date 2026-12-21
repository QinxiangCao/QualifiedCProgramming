import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program
import SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program
open SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance climbing_stairs_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def climbStairs_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def climbStairs_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  ((( &( "curr" ) )) # Int |->_)
  ** ((( &( "prev" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def climbStairs_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "curr" ) )) # Int |-> (1))
  ** ((( &( "prev" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def climbStairs_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((prev + curr) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev + curr)) ”
) ∨
(
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((prev + curr) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev + curr)) ”
)

noncomputable def climbStairs_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((prev + curr) <= INT_MAX) ”

noncomputable def climbStairs_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((INT_MIN) <= (prev + curr)) ”

noncomputable def climbStairs_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |-> ((prev + curr)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (curr))
  ** ((( &( "curr" ) )) # Int |-> ((prev + curr)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def climbStairs_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |-> ((prev + curr)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (curr))
  ** ((( &( "curr" ) )) # Int |-> ((prev + curr)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def climbStairs_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 45) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (ClimbingStairsCount (2 - 2) 1) ” &&
  “ (ClimbingStairsCount (2 - 1) 1) ”
  &&  emp
) ∨
(
forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount (2 - 1) 1) ” &&
  “ (ClimbingStairsCount (2 - 2) 1) ”
  &&  emp
)

noncomputable def climbStairs_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  (ClimbingStairsCount (2 - 1) 1)

noncomputable def climbStairs_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  (ClimbingStairsCount (2 - 2) 1)

noncomputable def climbStairs_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 45) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= curr) ” &&
  “ ((0 : Int) <= (prev + curr)) ” &&
  “ (ClimbingStairsCount ((i + 1) - 2) curr) ” &&
  “ (ClimbingStairsCount ((i + 1) - 1) (prev + curr)) ”
  &&  emp
) ∨
(
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount ((i + 1) - 1) (prev + curr)) ” &&
  “ (ClimbingStairsCount ((i + 1) - 2) curr) ”
  &&  emp
)

noncomputable def climbStairs_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  (ClimbingStairsCount ((i + 1) - 1) (prev + curr))

noncomputable def climbStairs_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  (ClimbingStairsCount ((i + 1) - 2) curr)

noncomputable def climbStairs_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount n curr) ”
  &&  emp
) ∨
(
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount n curr) ”
  &&  emp
)

noncomputable def climbStairs_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  (ClimbingStairsCount n curr)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_climbStairs_safety_wit_1 : climbStairs_safety_wit_1 (programVariables := programVariables)
  proof_of_climbStairs_safety_wit_2 : climbStairs_safety_wit_2 (programVariables := programVariables)
  proof_of_climbStairs_safety_wit_3 : climbStairs_safety_wit_3 (programVariables := programVariables)
  proof_of_climbStairs_safety_wit_5 : climbStairs_safety_wit_5 (programVariables := programVariables)
  proof_of_climbStairs_safety_wit_6 : climbStairs_safety_wit_6 (programVariables := programVariables)
  proof_of_climbStairs_safety_wit_4 : climbStairs_safety_wit_4 (programVariables := programVariables)
  proof_of_climbStairs_entail_wit_1 : climbStairs_entail_wit_1 (programVariables := programVariables)
  proof_of_climbStairs_entail_wit_2 : climbStairs_entail_wit_2 (programVariables := programVariables)
  proof_of_climbStairs_return_wit_1 : climbStairs_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_goal
