import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P048_1607E_robot_on_the_board_1_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "maxc" ) )) # Int |->_)
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "minc" ) )) # Int |->_)
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "maxr" ) )) # Int |->_)
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "minr" ) )) # Int |->_)
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "bc" ) )) # Int |->_)
  ** ((( &( "br" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "br" ) )) # Int |->_)
  ** ((( &( "maxc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |->_)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |->_)
  ** ((( &( "bc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "br" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((1 - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - (0 : Int))) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |->_)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |->_)
  ** ((( &( "bc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "br" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |-> ((1 - (0 : Int))))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |->_)
  ** ((( &( "bc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "br" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((1 - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - (0 : Int))) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |-> ((1 - (0 : Int))))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |->_)
  ** ((( &( "bc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "br" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |-> ((1 - (0 : Int))))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |-> ((1 - (0 : Int))))
  ** ((( &( "bc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "br" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minc" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "minr" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "c" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (85 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 85) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ ((r - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (68 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 68) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH28 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH28 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH28 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (76 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 76) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH28 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH29 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ ((c - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c - 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH28 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH29 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH28 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH29 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH27 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH28 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH29 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((r - 1) > maxr)) (PreH2 : ((r - 1) < minr)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= ((@Zlength Int) (moves)))) (PreH12 : ((-i) <= r)) (PreH13 : (r <= i)) (PreH14 : ((-i) <= c)) (PreH15 : (c <= i)) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : (br = (0 : Int))) (PreH25 : (bc = (0 : Int))) (PreH26 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH27 : (WindowFits n m minr maxr minc maxc)) (PreH28 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxr" ) )) # Int |->_)
  ** ((( &( "nminr" ) )) # Int |-> ((r - 1)))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((r + 1) > maxr)) (PreH2 : ((r + 1) < minr)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= ((@Zlength Int) (moves)))) (PreH12 : ((-i) <= r)) (PreH13 : (r <= i)) (PreH14 : ((-i) <= c)) (PreH15 : (c <= i)) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : (br = (0 : Int))) (PreH25 : (bc = (0 : Int))) (PreH26 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH27 : (WindowFits n m minr maxr minc maxc)) (PreH28 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH30 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxr" ) )) # Int |->_)
  ** ((( &( "nminr" ) )) # Int |-> ((r + 1)))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r + 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (r > maxr)) (PreH2 : (r < minr)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= ((@Zlength Int) (moves)))) (PreH12 : ((-i) <= r)) (PreH13 : (r <= i)) (PreH14 : ((-i) <= c)) (PreH15 : (c <= i)) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : (br = (0 : Int))) (PreH25 : (bc = (0 : Int))) (PreH26 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH27 : (WindowFits n m minr maxr minc maxc)) (PreH28 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH30 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH31 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxr" ) )) # Int |->_)
  ** ((( &( "nminr" ) )) # Int |-> (r))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c - 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (r > maxr)) (PreH2 : (r < minr)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= ((@Zlength Int) (moves)))) (PreH12 : ((-i) <= r)) (PreH13 : (r <= i)) (PreH14 : ((-i) <= c)) (PreH15 : (c <= i)) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : (br = (0 : Int))) (PreH25 : (bc = (0 : Int))) (PreH26 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH27 : (WindowFits n m minr maxr minc maxc)) (PreH28 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH30 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH31 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxr" ) )) # Int |->_)
  ** ((( &( "nminr" ) )) # Int |-> (r))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c + 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> (c))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> ((r - 1)))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> (c))
  ** ((( &( "nmaxr" ) )) # Int |-> ((r - 1)))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> (c))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> (c))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> ((r + 1)))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r + 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> (c))
  ** ((( &( "nmaxr" ) )) # Int |-> ((r + 1)))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r + 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> (c))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r + 1)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> ((c - 1)))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> (r))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c - 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> ((c - 1)))
  ** ((( &( "nmaxr" ) )) # Int |-> (r))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c - 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> ((c - 1)))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c - 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> ((c + 1)))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> (r))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c + 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> ((c + 1)))
  ** ((( &( "nmaxr" ) )) # Int |-> (r))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c + 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  ((( &( "nmaxc" ) )) # Int |->_)
  ** ((( &( "nminc" ) )) # Int |-> ((c + 1)))
  ** ((( &( "nmaxr" ) )) # Int |-> (maxr))
  ** ((( &( "nminr" ) )) # Int |-> (minr))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> ((c + 1)))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < ((@Zlength Int) (moves)))) (PreH10 : ((-(i + 1)) <= r)) (PreH11 : (r <= (i + 1))) (PreH12 : ((-(i + 1)) <= c)) (PreH13 : (c <= (i + 1))) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : ((-(i + 1)) <= nminr)) (PreH23 : (nminr <= (0 : Int))) (PreH24 : ((0 : Int) <= nmaxr)) (PreH25 : (nmaxr <= (i + 1))) (PreH26 : ((-(i + 1)) <= nminc)) (PreH27 : (nminc <= (0 : Int))) (PreH28 : ((0 : Int) <= nmaxc)) (PreH29 : (nmaxc <= (i + 1))) (PreH30 : (br = (0 : Int))) (PreH31 : (bc = (0 : Int))) (PreH32 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH33 : (WindowFits n m minr maxr minc maxc)) (PreH34 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "nminr" ) )) # Int |-> (nminr))
  ** ((( &( "nmaxr" ) )) # Int |-> (nmaxr))
  ** ((( &( "nminc" ) )) # Int |-> (nminc))
  ** ((( &( "nmaxc" ) )) # Int |-> (nmaxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ ((nmaxr - nminr) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (nmaxr - nminr)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxr - nminr) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (1 <= ((@Zlength Int) (moves)))) (PreH7 : (((@Zlength Int) (moves)) <= 1000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (moves)))) (PreH11 : ((-(i + 1)) <= r)) (PreH12 : (r <= (i + 1))) (PreH13 : ((-(i + 1)) <= c)) (PreH14 : (c <= (i + 1))) (PreH15 : ((-i) <= minr)) (PreH16 : (minr <= (0 : Int))) (PreH17 : ((0 : Int) <= maxr)) (PreH18 : (maxr <= i)) (PreH19 : ((-i) <= minc)) (PreH20 : (minc <= (0 : Int))) (PreH21 : ((0 : Int) <= maxc)) (PreH22 : (maxc <= i)) (PreH23 : ((-(i + 1)) <= nminr)) (PreH24 : (nminr <= (0 : Int))) (PreH25 : ((0 : Int) <= nmaxr)) (PreH26 : (nmaxr <= (i + 1))) (PreH27 : ((-(i + 1)) <= nminc)) (PreH28 : (nminc <= (0 : Int))) (PreH29 : ((0 : Int) <= nmaxc)) (PreH30 : (nmaxc <= (i + 1))) (PreH31 : (br = (0 : Int))) (PreH32 : (bc = (0 : Int))) (PreH33 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH34 : (WindowFits n m minr maxr minc maxc)) (PreH35 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "nminr" ) )) # Int |-> (nminr))
  ** ((( &( "nmaxr" ) )) # Int |-> (nmaxr))
  ** ((( &( "nminc" ) )) # Int |-> (nminc))
  ** ((( &( "nmaxc" ) )) # Int |-> (nmaxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ ((nmaxc - nminc) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (nmaxc - nminc)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) < m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (nminr))
  ** ((( &( "maxr" ) )) # Int |-> (nmaxr))
  ** ((( &( "minc" ) )) # Int |-> (nminc))
  ** ((( &( "maxc" ) )) # Int |-> (nmaxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) < m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (nminr))
  ** ((( &( "maxr" ) )) # Int |-> (nmaxr))
  ** ((( &( "minc" ) )) # Int |-> (nminc))
  ** ((( &( "maxc" ) )) # Int |-> (nmaxc))
  ** ((( &( "br" ) )) # Int |-> (br))
  ** ((( &( "bc" ) )) # Int |-> (bc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((-((@Zlength Int) (moves))) <= r)) (PreH9 : (r <= ((@Zlength Int) (moves)))) (PreH10 : ((-((@Zlength Int) (moves))) <= c)) (PreH11 : (c <= ((@Zlength Int) (moves)))) (PreH12 : ((-((@Zlength Int) (moves))) <= minr)) (PreH13 : (minr <= (0 : Int))) (PreH14 : ((0 : Int) <= maxr)) (PreH15 : (maxr <= ((@Zlength Int) (moves)))) (PreH16 : ((-((@Zlength Int) (moves))) <= minc)) (PreH17 : (minc <= (0 : Int))) (PreH18 : ((0 : Int) <= maxc)) (PreH19 : (maxc <= ((@Zlength Int) (moves)))) (PreH20 : (br = (0 : Int))) (PreH21 : (bc = (0 : Int))) (PreH22 : (OptimalPrefixWindow n m moves minr maxr minc maxc)) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |-> (1))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (minr))
  ** ((( &( "bc" ) )) # Int |-> (minc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((1 - minr) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - minr)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((-((@Zlength Int) (moves))) <= r)) (PreH9 : (r <= ((@Zlength Int) (moves)))) (PreH10 : ((-((@Zlength Int) (moves))) <= c)) (PreH11 : (c <= ((@Zlength Int) (moves)))) (PreH12 : ((-((@Zlength Int) (moves))) <= minr)) (PreH13 : (minr <= (0 : Int))) (PreH14 : ((0 : Int) <= maxr)) (PreH15 : (maxr <= ((@Zlength Int) (moves)))) (PreH16 : ((-((@Zlength Int) (moves))) <= minc)) (PreH17 : (minc <= (0 : Int))) (PreH18 : ((0 : Int) <= maxc)) (PreH19 : (maxc <= ((@Zlength Int) (moves)))) (PreH20 : (br = (0 : Int))) (PreH21 : (bc = (0 : Int))) (PreH22 : (OptimalPrefixWindow n m moves minr maxr minc maxc)) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |-> (1))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (minr))
  ** ((( &( "bc" ) )) # Int |-> (minc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((-((@Zlength Int) (moves))) <= r)) (PreH9 : (r <= ((@Zlength Int) (moves)))) (PreH10 : ((-((@Zlength Int) (moves))) <= c)) (PreH11 : (c <= ((@Zlength Int) (moves)))) (PreH12 : ((-((@Zlength Int) (moves))) <= minr)) (PreH13 : (minr <= (0 : Int))) (PreH14 : ((0 : Int) <= maxr)) (PreH15 : (maxr <= ((@Zlength Int) (moves)))) (PreH16 : ((-((@Zlength Int) (moves))) <= minc)) (PreH17 : (minc <= (0 : Int))) (PreH18 : ((0 : Int) <= maxc)) (PreH19 : (maxc <= ((@Zlength Int) (moves)))) (PreH20 : (br = (0 : Int))) (PreH21 : (bc = (0 : Int))) (PreH22 : (OptimalPrefixWindow n m moves minr maxr minc maxc)) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |-> ((1 - minr)))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (minr))
  ** ((( &( "bc" ) )) # Int |-> (minc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((1 - minc) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 - minc)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((-((@Zlength Int) (moves))) <= r)) (PreH9 : (r <= ((@Zlength Int) (moves)))) (PreH10 : ((-((@Zlength Int) (moves))) <= c)) (PreH11 : (c <= ((@Zlength Int) (moves)))) (PreH12 : ((-((@Zlength Int) (moves))) <= minr)) (PreH13 : (minr <= (0 : Int))) (PreH14 : ((0 : Int) <= maxr)) (PreH15 : (maxr <= ((@Zlength Int) (moves)))) (PreH16 : ((-((@Zlength Int) (moves))) <= minc)) (PreH17 : (minc <= (0 : Int))) (PreH18 : ((0 : Int) <= maxc)) (PreH19 : (maxc <= ((@Zlength Int) (moves)))) (PreH20 : (br = (0 : Int))) (PreH21 : (bc = (0 : Int))) (PreH22 : (OptimalPrefixWindow n m moves minr maxr minc maxc)) ,
  ((( &( "row" ) )) # Ptr |-> (row))
  ** ((row) # Int |-> ((1 - minr)))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** ((col) # Int |-> (1))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "minr" ) )) # Int |-> (minr))
  ** ((( &( "maxr" ) )) # Int |-> (maxr))
  ** ((( &( "minc" ) )) # Int |-> (minc))
  ** ((( &( "maxc" ) )) # Int |-> (maxc))
  ** ((( &( "br" ) )) # Int |-> (minr))
  ** ((( &( "bc" ) )) # Int |-> (minc))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((row) # Int |-> ((1 - (0 : Int))))
  ** ((col) # Int |-> ((1 - (0 : Int))))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (moves))) ” &&
  “ ((-(0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-(0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-(0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-(0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (PrefixWindow moves (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ (WindowFits n m (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((1 - (0 : Int)) <= INT_MAX)) (PreH2 : ((1 - (0 : Int)) >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((row) # Int |-> ((1 - (0 : Int))))
  ** ((col) # Int |-> ((1 - (0 : Int))))
|--
  “ (WindowFits n m (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ (PrefixWindow moves (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((1 - (0 : Int)) <= INT_MAX)) (PreH2 : ((1 - (0 : Int)) >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((row) # Int |-> ((1 - (0 : Int))))
  ** ((col) # Int |-> ((1 - (0 : Int))))
|--
  “ (WindowFits n m (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((1 - (0 : Int)) <= INT_MAX)) (PreH2 : ((1 - (0 : Int)) >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((row) # Int |-> ((1 - (0 : Int))))
  ** ((col) # Int |-> ((1 - (0 : Int))))
|--
  “ (PrefixWindow moves (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((1 - (0 : Int)) <= INT_MAX)) (PreH2 : ((1 - (0 : Int)) >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  ((row) # Int |-> ((1 - (0 : Int))))
  ** ((col) # Int |-> ((1 - (0 : Int))))
|--
  (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr c maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr c maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr c maxc)

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr minc c) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr minc c) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr minc c)

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c (r - 1) maxr minc maxc)

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) c maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) c maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) c maxc)

noncomputable def solver_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) minc c) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) minc c) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) minc c)

noncomputable def solver_entail_wit_2_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c minr (r - 1) minc maxc)

noncomputable def solver_entail_wit_2_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) > maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c minr maxr c maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c minr maxr c maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c minr maxr c maxc)

noncomputable def solver_entail_wit_2_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c minr maxr minc c) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c minr maxr minc c) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c minr maxr minc c)

noncomputable def solver_entail_wit_2_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r - 1)) ” &&
  “ ((r - 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r - 1) c minr maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r - 1) c minr maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r - 1) c minr maxr minc maxc)

noncomputable def solver_entail_wit_2_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r - 1) <= maxr)) (PreH4 : ((r - 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr c maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr c maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr c maxc)

noncomputable def solver_entail_wit_2_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr minc c) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr minc c) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr minc c)

noncomputable def solver_entail_wit_2_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c (r + 1) maxr minc maxc)

noncomputable def solver_entail_wit_2_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) c maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) c maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) c maxc)

noncomputable def solver_entail_wit_2_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) minc c) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) minc c) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) minc c)

noncomputable def solver_entail_wit_2_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c minr (r + 1) minc maxc)

noncomputable def solver_entail_wit_2_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) > maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c minr maxr c maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c minr maxr c maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c minr maxr c maxc)

noncomputable def solver_entail_wit_2_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c < minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c minr maxr minc c) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c minr maxr minc c) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c minr maxr minc c)

noncomputable def solver_entail_wit_2_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c > maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= (r + 1)) ” &&
  “ ((r + 1) <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) (r + 1) c minr maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) (r + 1) c minr maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) (r + 1) c minr maxr minc maxc)

noncomputable def solver_entail_wit_2_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (c <= maxc)) (PreH2 : (c >= minc)) (PreH3 : ((r + 1) <= maxr)) (PreH4 : ((r + 1) >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) r maxr (c - 1) maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) r maxr (c - 1) maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) r maxr (c - 1) maxc)

noncomputable def solver_entail_wit_2_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) r maxr minc (c - 1)) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) r maxr minc (c - 1)) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) r maxr minc (c - 1))

noncomputable def solver_entail_wit_2_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) r maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) r maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) r maxr minc maxc)

noncomputable def solver_entail_wit_2_21_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) minr r (c - 1) maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) minr r (c - 1) maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) minr r (c - 1) maxc)

noncomputable def solver_entail_wit_2_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) minr r minc (c - 1)) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) minr r minc (c - 1)) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) minr r minc (c - 1))

noncomputable def solver_entail_wit_2_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) minr r minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) minr r minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) minr r minc maxc)

noncomputable def solver_entail_wit_2_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) minr maxr (c - 1) maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) minr maxr (c - 1) maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) minr maxr (c - 1) maxc)

noncomputable def solver_entail_wit_2_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) minr maxr minc (c - 1)) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) minr maxr minc (c - 1)) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) minr maxr minc (c - 1))

noncomputable def solver_entail_wit_2_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) > maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c - 1)) ” &&
  “ ((c - 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c - 1) minr maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c - 1) minr maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c - 1) minr maxr minc maxc)

noncomputable def solver_entail_wit_2_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c - 1) <= maxc)) (PreH2 : ((c - 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 = (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) r maxr (c + 1) maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) r maxr (c + 1) maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) r maxr (c + 1) maxc)

noncomputable def solver_entail_wit_2_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) r maxr minc (c + 1)) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) r maxr minc (c + 1)) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) r maxr minc (c + 1))

noncomputable def solver_entail_wit_2_29_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) r maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) r maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) r maxr minc maxc)

noncomputable def solver_entail_wit_2_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r < minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) minr r (c + 1) maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) minr r (c + 1) maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_31_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) minr r (c + 1) maxc)

noncomputable def solver_entail_wit_2_31_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) minr r minc (c + 1)) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) minr r minc (c + 1)) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) minr r minc (c + 1))

noncomputable def solver_entail_wit_2_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) minr r minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) minr r minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_33_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) minr r minc maxc)

noncomputable def solver_entail_wit_2_33_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r > maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) minr maxr (c + 1) maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) minr maxr (c + 1) maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_34_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) minr maxr (c + 1) maxc)

noncomputable def solver_entail_wit_2_34_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) < minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) minr maxr minc (c + 1)) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) minr maxr minc (c + 1)) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_35_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) minr maxr minc (c + 1))

noncomputable def solver_entail_wit_2_35_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) > maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_2_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  EX oldr : Int, EX oldc : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= (c + 1)) ” &&
  “ ((c + 1) <= (i + 1)) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ ((-(i + 1)) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i oldr oldc minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ (PrefixWindow moves (i + 1) r (c + 1) minr maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  TT && emp 
|--
  “ (PrefixWindow moves (i + 1) r (c + 1) minr maxr minc maxc) ” &&
  “ (i < ((@Zlength Int) (moves))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_36_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (PrefixWindow moves (i + 1) r (c + 1) minr maxr minc maxc)

noncomputable def solver_entail_wit_2_36_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((c + 1) <= maxc)) (PreH2 : ((c + 1) >= minc)) (PreH3 : (r <= maxr)) (PreH4 : (r >= minr)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (moves)))) (PreH14 : ((-i) <= r)) (PreH15 : (r <= i)) (PreH16 : ((-i) <= c)) (PreH17 : (c <= i)) (PreH18 : ((-i) <= minr)) (PreH19 : (minr <= (0 : Int))) (PreH20 : ((0 : Int) <= maxr)) (PreH21 : (maxr <= i)) (PreH22 : ((-i) <= minc)) (PreH23 : (minc <= (0 : Int))) (PreH24 : ((0 : Int) <= maxc)) (PreH25 : (maxc <= i)) (PreH26 : (br = (0 : Int))) (PreH27 : (bc = (0 : Int))) (PreH28 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH29 : (WindowFits n m minr maxr minc maxc)) (PreH30 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH31 : (85 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH32 : (68 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH33 : (76 ≠ (Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) ,
  (i < ((@Zlength Int) (moves)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) < m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (moves))) ” &&
  “ ((-(i + 1)) <= r) ” &&
  “ (r <= (i + 1)) ” &&
  “ ((-(i + 1)) <= c) ” &&
  “ (c <= (i + 1)) ” &&
  “ ((-(i + 1)) <= nminr) ” &&
  “ (nminr <= (0 : Int)) ” &&
  “ ((0 : Int) <= nmaxr) ” &&
  “ (nmaxr <= (i + 1)) ” &&
  “ ((-(i + 1)) <= nminc) ” &&
  “ (nminc <= (0 : Int)) ” &&
  “ ((0 : Int) <= nmaxc) ” &&
  “ (nmaxc <= (i + 1)) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc) ” &&
  “ (WindowFits n m nminr nmaxr nminc nmaxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) < m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  TT && emp 
|--
  “ (WindowFits n m nminr nmaxr nminc nmaxc) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) < m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  (WindowFits n m nminr nmaxr nminc nmaxc)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((-((@Zlength Int) (moves))) <= r) ” &&
  “ (r <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= c) ” &&
  “ (c <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= ((@Zlength Int) (moves))) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (OptimalPrefixWindow n m moves minr maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (OptimalPrefixWindow n m moves minr maxr minc maxc) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (OptimalPrefixWindow n m moves minr maxr minc maxc)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxr - nminr) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (1 <= ((@Zlength Int) (moves)))) (PreH7 : (((@Zlength Int) (moves)) <= 1000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (moves)))) (PreH11 : ((-(i + 1)) <= r)) (PreH12 : (r <= (i + 1))) (PreH13 : ((-(i + 1)) <= c)) (PreH14 : (c <= (i + 1))) (PreH15 : ((-i) <= minr)) (PreH16 : (minr <= (0 : Int))) (PreH17 : ((0 : Int) <= maxr)) (PreH18 : (maxr <= i)) (PreH19 : ((-i) <= minc)) (PreH20 : (minc <= (0 : Int))) (PreH21 : ((0 : Int) <= maxc)) (PreH22 : (maxc <= i)) (PreH23 : ((-(i + 1)) <= nminr)) (PreH24 : (nminr <= (0 : Int))) (PreH25 : ((0 : Int) <= nmaxr)) (PreH26 : (nmaxr <= (i + 1))) (PreH27 : ((-(i + 1)) <= nminc)) (PreH28 : (nminc <= (0 : Int))) (PreH29 : ((0 : Int) <= nmaxc)) (PreH30 : (nmaxc <= (i + 1))) (PreH31 : (br = (0 : Int))) (PreH32 : (bc = (0 : Int))) (PreH33 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH34 : (WindowFits n m minr maxr minc maxc)) (PreH35 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((-((@Zlength Int) (moves))) <= r) ” &&
  “ (r <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= c) ” &&
  “ (c <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= ((@Zlength Int) (moves))) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (OptimalPrefixWindow n m moves minr maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxr - nminr) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (1 <= ((@Zlength Int) (moves)))) (PreH7 : (((@Zlength Int) (moves)) <= 1000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (moves)))) (PreH11 : ((-(i + 1)) <= r)) (PreH12 : (r <= (i + 1))) (PreH13 : ((-(i + 1)) <= c)) (PreH14 : (c <= (i + 1))) (PreH15 : ((-i) <= minr)) (PreH16 : (minr <= (0 : Int))) (PreH17 : ((0 : Int) <= maxr)) (PreH18 : (maxr <= i)) (PreH19 : ((-i) <= minc)) (PreH20 : (minc <= (0 : Int))) (PreH21 : ((0 : Int) <= maxc)) (PreH22 : (maxc <= i)) (PreH23 : ((-(i + 1)) <= nminr)) (PreH24 : (nminr <= (0 : Int))) (PreH25 : ((0 : Int) <= nmaxr)) (PreH26 : (nmaxr <= (i + 1))) (PreH27 : ((-(i + 1)) <= nminc)) (PreH28 : (nminc <= (0 : Int))) (PreH29 : ((0 : Int) <= nmaxc)) (PreH30 : (nmaxc <= (i + 1))) (PreH31 : (br = (0 : Int))) (PreH32 : (bc = (0 : Int))) (PreH33 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH34 : (WindowFits n m minr maxr minc maxc)) (PreH35 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  TT && emp 
|--
  “ (OptimalPrefixWindow n m moves minr maxr minc maxc) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxr - nminr) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (1 <= ((@Zlength Int) (moves)))) (PreH7 : (((@Zlength Int) (moves)) <= 1000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (moves)))) (PreH11 : ((-(i + 1)) <= r)) (PreH12 : (r <= (i + 1))) (PreH13 : ((-(i + 1)) <= c)) (PreH14 : (c <= (i + 1))) (PreH15 : ((-i) <= minr)) (PreH16 : (minr <= (0 : Int))) (PreH17 : ((0 : Int) <= maxr)) (PreH18 : (maxr <= i)) (PreH19 : ((-i) <= minc)) (PreH20 : (minc <= (0 : Int))) (PreH21 : ((0 : Int) <= maxc)) (PreH22 : (maxc <= i)) (PreH23 : ((-(i + 1)) <= nminr)) (PreH24 : (nminr <= (0 : Int))) (PreH25 : ((0 : Int) <= nmaxr)) (PreH26 : (nmaxr <= (i + 1))) (PreH27 : ((-(i + 1)) <= nminc)) (PreH28 : (nminc <= (0 : Int))) (PreH29 : ((0 : Int) <= nmaxc)) (PreH30 : (nmaxc <= (i + 1))) (PreH31 : (br = (0 : Int))) (PreH32 : (bc = (0 : Int))) (PreH33 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH34 : (WindowFits n m minr maxr minc maxc)) (PreH35 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  (OptimalPrefixWindow n m moves minr maxr minc maxc)

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) >= m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((-((@Zlength Int) (moves))) <= r) ” &&
  “ (r <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= c) ” &&
  “ (c <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= ((@Zlength Int) (moves))) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (OptimalPrefixWindow n m moves minr maxr minc maxc) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) >= m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  TT && emp 
|--
  “ (OptimalPrefixWindow n m moves minr maxr minc maxc) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (n : Int) (m : Int) (oldr : Int) (oldc : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (nminr : Int) (nmaxr : Int) (nminc : Int) (nmaxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((nmaxc - nminc) >= m)) (PreH2 : ((nmaxr - nminr) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (1 <= ((@Zlength Int) (moves)))) (PreH8 : (((@Zlength Int) (moves)) <= 1000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (moves)))) (PreH12 : ((-(i + 1)) <= r)) (PreH13 : (r <= (i + 1))) (PreH14 : ((-(i + 1)) <= c)) (PreH15 : (c <= (i + 1))) (PreH16 : ((-i) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= i)) (PreH20 : ((-i) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= i)) (PreH24 : ((-(i + 1)) <= nminr)) (PreH25 : (nminr <= (0 : Int))) (PreH26 : ((0 : Int) <= nmaxr)) (PreH27 : (nmaxr <= (i + 1))) (PreH28 : ((-(i + 1)) <= nminc)) (PreH29 : (nminc <= (0 : Int))) (PreH30 : ((0 : Int) <= nmaxc)) (PreH31 : (nmaxc <= (i + 1))) (PreH32 : (br = (0 : Int))) (PreH33 : (bc = (0 : Int))) (PreH34 : (PrefixWindow moves i oldr oldc minr maxr minc maxc)) (PreH35 : (WindowFits n m minr maxr minc maxc)) (PreH36 : (PrefixWindow moves (i + 1) r c nminr nmaxr nminc nmaxc)) ,
  (OptimalPrefixWindow n m moves minr maxr minc maxc)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((-((@Zlength Int) (moves))) <= r)) (PreH9 : (r <= ((@Zlength Int) (moves)))) (PreH10 : ((-((@Zlength Int) (moves))) <= c)) (PreH11 : (c <= ((@Zlength Int) (moves)))) (PreH12 : ((-((@Zlength Int) (moves))) <= minr)) (PreH13 : (minr <= (0 : Int))) (PreH14 : ((0 : Int) <= maxr)) (PreH15 : (maxr <= ((@Zlength Int) (moves)))) (PreH16 : ((-((@Zlength Int) (moves))) <= minc)) (PreH17 : (minc <= (0 : Int))) (PreH18 : ((0 : Int) <= maxc)) (PreH19 : (maxc <= ((@Zlength Int) (moves)))) (PreH20 : (br = (0 : Int))) (PreH21 : (bc = (0 : Int))) (PreH22 : (OptimalPrefixWindow n m moves minr maxr minc maxc)) ,
  ((row) # Int |-> ((1 - minr)))
  ** ((col) # Int |-> ((1 - minc)))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX out : (Int × Int),
  “ (Spec n m moves out) ”
  &&  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (((@Prod.fst Int Int) (out)) :: (@List.nil Int)))
  ** (intArray.full col 1 (((@Prod.snd Int Int) (out)) :: (@List.nil Int)))
) ∨
(
forall (moves : (List Int)) (n : Int) (m : Int) (row : Int) (col : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : ((1 - minc) <= INT_MAX)) (PreH2 : ((1 - minr) <= INT_MAX)) (PreH3 : ((1 - minc) >= INT_MIN)) (PreH4 : ((1 - minr) >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000000)) (PreH9 : (1 <= ((@Zlength Int) (moves)))) (PreH10 : (((@Zlength Int) (moves)) <= 1000000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH12 : ((-((@Zlength Int) (moves))) <= r)) (PreH13 : (r <= ((@Zlength Int) (moves)))) (PreH14 : ((-((@Zlength Int) (moves))) <= c)) (PreH15 : (c <= ((@Zlength Int) (moves)))) (PreH16 : ((-((@Zlength Int) (moves))) <= minr)) (PreH17 : (minr <= (0 : Int))) (PreH18 : ((0 : Int) <= maxr)) (PreH19 : (maxr <= ((@Zlength Int) (moves)))) (PreH20 : ((-((@Zlength Int) (moves))) <= minc)) (PreH21 : (minc <= (0 : Int))) (PreH22 : ((0 : Int) <= maxc)) (PreH23 : (maxc <= ((@Zlength Int) (moves)))) (PreH24 : (br = (0 : Int))) (PreH25 : (bc = (0 : Int))) (PreH26 : (OptimalPrefixWindow n m moves minr maxr minc maxc)) ,
  ((row) # Int |-> ((1 - minr)))
  ** ((col) # Int |-> ((1 - minc)))
|--
  EX out : (Int × Int),
  “ (Spec n m moves out) ”
  &&  (intArray.full row 1 (((@Prod.fst Int Int) (out)) :: (@List.nil Int)))
  ** (intArray.full col 1 (((@Prod.snd Int Int) (out)) :: (@List.nil Int)))
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85)))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (moves)))) -> (((((Znth i moves (0 : Int)) = 76) ∨ ((Znth i moves (0 : Int)) = 82)) ∨ ((Znth i moves (0 : Int)) = 68)) ∨ ((Znth i moves (0 : Int)) = 85))) ”
  &&  (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (moves))) ” &&
  “ ((-i) <= r) ” &&
  “ (r <= i) ” &&
  “ ((-i) <= c) ” &&
  “ (c <= i) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i r c minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (i : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (moves)))) (PreH10 : ((-i) <= r)) (PreH11 : (r <= i)) (PreH12 : ((-i) <= c)) (PreH13 : (c <= i)) (PreH14 : ((-i) <= minr)) (PreH15 : (minr <= (0 : Int))) (PreH16 : ((0 : Int) <= maxr)) (PreH17 : (maxr <= i)) (PreH18 : ((-i) <= minc)) (PreH19 : (minc <= (0 : Int))) (PreH20 : ((0 : Int) <= maxc)) (PreH21 : (maxc <= i)) (PreH22 : (br = (0 : Int))) (PreH23 : (bc = (0 : Int))) (PreH24 : (PrefixWindow moves i r c minr maxr minc maxc)) (PreH25 : (WindowFits n m minr maxr minc maxc)) (PreH26 : ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (moves))) ” &&
  “ ((-i) <= r) ” &&
  “ (r <= i) ” &&
  “ ((-i) <= c) ” &&
  “ (c <= i) ” &&
  “ ((-i) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= i) ” &&
  “ ((-i) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= i) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (PrefixWindow moves i r c minr maxr minc maxc) ” &&
  “ (WindowFits n m minr maxr minc maxc) ” &&
  “ ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (moves ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (moves : (List Int)) (s : Int) (n : Int) (m : Int) (row : Int) (col : Int) (r : Int) (c : Int) (minr : Int) (maxr : Int) (minc : Int) (maxc : Int) (br : Int) (bc : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (1 <= ((@Zlength Int) (moves)))) (PreH6 : (((@Zlength Int) (moves)) <= 1000000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85)))) (PreH8 : ((-((@Zlength Int) (moves))) <= r)) (PreH9 : (r <= ((@Zlength Int) (moves)))) (PreH10 : ((-((@Zlength Int) (moves))) <= c)) (PreH11 : (c <= ((@Zlength Int) (moves)))) (PreH12 : ((-((@Zlength Int) (moves))) <= minr)) (PreH13 : (minr <= (0 : Int))) (PreH14 : ((0 : Int) <= maxr)) (PreH15 : (maxr <= ((@Zlength Int) (moves)))) (PreH16 : ((-((@Zlength Int) (moves))) <= minc)) (PreH17 : (minc <= (0 : Int))) (PreH18 : ((0 : Int) <= maxc)) (PreH19 : (maxc <= ((@Zlength Int) (moves)))) (PreH20 : (br = (0 : Int))) (PreH21 : (bc = (0 : Int))) (PreH22 : (OptimalPrefixWindow n m moves minr maxr minc maxc)) ,
  (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (1 <= ((@Zlength Int) (moves))) ” &&
  “ (((@Zlength Int) (moves)) <= 1000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (moves)))) -> (((((Znth k moves (0 : Int)) = 76) ∨ ((Znth k moves (0 : Int)) = 82)) ∨ ((Znth k moves (0 : Int)) = 68)) ∨ ((Znth k moves (0 : Int)) = 85))) ” &&
  “ ((-((@Zlength Int) (moves))) <= r) ” &&
  “ (r <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= c) ” &&
  “ (c <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minr) ” &&
  “ (minr <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxr) ” &&
  “ (maxr <= ((@Zlength Int) (moves))) ” &&
  “ ((-((@Zlength Int) (moves))) <= minc) ” &&
  “ (minc <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxc) ” &&
  “ (maxc <= ((@Zlength Int) (moves))) ” &&
  “ (br = (0 : Int)) ” &&
  “ (bc = (0 : Int)) ” &&
  “ (OptimalPrefixWindow n m moves minr maxr minc maxc) ”
  &&  (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
  ** (charArray.full s (((@Zlength Int) (moves)) + 1) (moves ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (row : Int) (col : Int) ,
  (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  ((row) # Int |->_)
  ** ((col) # Int |->_)
) ∨
(
forall (row : Int) (col : Int) ,
  (intArray.undef_full row 1)
  ** (intArray.undef_full col 1)
|--
  EX x : Int, EX x_2 : Int,
  ((col) # Int |-> (x_2))
  ** ((row) # Int |-> (x))
)

noncomputable def solver_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (row : Int) (col : Int) ,
  (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  ((row) # Int |-> (1))
  ** ((col) # Int |-> (1))
) ∨
(
forall (row : Int) (col : Int) ,
  (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  ((row) # Int |-> (1))
  ** ((col) # Int |-> (1))
)

noncomputable def solver_which_implies_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (row : Int) (col : Int) ,
  (intArray.full row 1 (1 :: (@List.nil Int)))
  ** (intArray.full col 1 (1 :: (@List.nil Int)))
|--
  ((row) # Int |-> (1))
  ** ((col) # Int |-> (1))


structure VC_Correct [programVariables : CEnv] : Type where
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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_5 : solver_entail_wit_2_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_6 : solver_entail_wit_2_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_7 : solver_entail_wit_2_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_8 : solver_entail_wit_2_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_9 : solver_entail_wit_2_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_10 : solver_entail_wit_2_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_11 : solver_entail_wit_2_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_12 : solver_entail_wit_2_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_13 : solver_entail_wit_2_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_14 : solver_entail_wit_2_14 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_15 : solver_entail_wit_2_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_16 : solver_entail_wit_2_16 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_17 : solver_entail_wit_2_17 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_18 : solver_entail_wit_2_18 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_19 : solver_entail_wit_2_19 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_20 : solver_entail_wit_2_20 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_21 : solver_entail_wit_2_21 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_22 : solver_entail_wit_2_22 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_23 : solver_entail_wit_2_23 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_24 : solver_entail_wit_2_24 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_25 : solver_entail_wit_2_25 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_26 : solver_entail_wit_2_26 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_27 : solver_entail_wit_2_27 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_28 : solver_entail_wit_2_28 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_29 : solver_entail_wit_2_29 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_30 : solver_entail_wit_2_30 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_31 : solver_entail_wit_2_31 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_32 : solver_entail_wit_2_32 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_33 : solver_entail_wit_2_33 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_34 : solver_entail_wit_2_34 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_35 : solver_entail_wit_2_35 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_36 : solver_entail_wit_2_36 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_2 : solver_which_implies_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P048_1607E_robot_on_the_board_1_goal
