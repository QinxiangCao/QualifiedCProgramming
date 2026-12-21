import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P024_1104B_game_with_string_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) ,
  ((( &( "moves" ) )) # Int |->_)
  ** ((( &( "top" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full ( &( "stack" ) ) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) ,
  ((( &( "top" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full ( &( "stack" ) ) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "moves" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "top" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full ( &( "stack" ) ) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ ((top - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top - 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ ((top - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top - 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ ((moves + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (moves + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ ((top + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ ((top + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (top + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "moves" ) )) # Int |-> ((moves + 1)))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top - 1)))
  ** ((( &( "moves" ) )) # Int |-> ((moves + 1)))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "top" ) )) # Int |-> ((top + 1)))
  ** ((( &( "moves" ) )) # Int |-> (moves))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Int) (reduced)))) (PreH9 : ((0 : Int) <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves)))) (PreH12 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH13 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** ((( &( "moves" ) )) # Int |-> (moves))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full ( &( "stack" ) ) 100005)
|--
  EX reduced : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = ((0 : Int) + (2 * (0 : Int)))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) reduced (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) (0 : Int) reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) (0 : Int) 100005)
) ∨
(
forall (text : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) ,
  TT && emp 
|--
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (@List.nil Int) (0 : Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) ,
  (PrefixGameState ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (@List.nil Int) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  EX reduced_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= (i + 1)) ” &&
  “ ((top - 1) = ((@Zlength Int) (reduced_2))) ” &&
  “ ((0 : Int) <= (moves + 1)) ” &&
  “ ((moves + 1) <= (i + 1)) ” &&
  “ ((i + 1) = ((top - 1) + (2 * (moves + 1)))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) reduced_2 (moves + 1)) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) (top - 1) reduced_2)
  ** (charArray.undef_seg ( &( "stack" ) ) (top - 1) 100005)
) ∨
(
forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) = (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  EX reduced_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (top - 1)) ” &&
  “ ((top - 1) <= (i + 1)) ” &&
  “ ((top - 1) = ((@Zlength Int) (reduced_2))) ” &&
  “ ((0 : Int) <= (moves + 1)) ” &&
  “ ((moves + 1) <= (i + 1)) ” &&
  “ ((i + 1) = ((top - 1) + (2 * (moves + 1)))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) reduced_2 (moves + 1)) ”
  &&  (charArray.full ( &( "stack" ) ) (top - 1) reduced_2)
  ** (charArray.undef_seg ( &( "stack" ) ) (top - 1) 100005)
)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX reduced_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= (i + 1)) ” &&
  “ ((top + 1) = ((@Zlength Int) (reduced_2))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= (i + 1)) ” &&
  “ ((i + 1) = ((top + 1) + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) reduced_2 moves) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) (top + 1) reduced_2)
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
) ∨
(
forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (((top + (2 * moves)) + 1)) (text)) (reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) moves) ” &&
  “ (((0 : Int) + 1) = ((@Zlength Int) ((reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int)))))) ” &&
  “ (((top + (2 * moves)) + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (PrefixGameState ((@sublist Int) ((0 : Int)) (((top + (2 * moves)) + 1)) (text)) (reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) moves)

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (((0 : Int) + 1) = ((@Zlength Int) ((reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))))

noncomputable def solver_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (((top + (2 * moves)) + 1) <= ((@Zlength Int) (text)))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) (top + 1) (reduced ++ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX reduced_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (top + 1)) ” &&
  “ ((top + 1) <= (i + 1)) ” &&
  “ ((top + 1) = ((@Zlength Int) (reduced_2))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= (i + 1)) ” &&
  “ ((i + 1) = ((top + 1) + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) reduced_2 moves) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) (top + 1) reduced_2)
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
) ∨
(
forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (((top + (2 * moves)) + 1)) (text)) (reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) moves) ” &&
  “ ((top + 1) = ((@Zlength Int) ((reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int)))))) ” &&
  “ (((top + (2 * moves)) + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (PrefixGameState ((@sublist Int) ((0 : Int)) (((top + (2 * moves)) + 1)) (text)) (reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) moves)

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  ((top + 1) = ((@Zlength Int) ((reduced ++ ((Znth (top + (2 * moves)) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))))

noncomputable def solver_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (((top + (2 * moves)) + 1) <= ((@Zlength Int) (text)))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Int) (reduced)))) (PreH9 : ((0 : Int) <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves)))) (PreH12 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH13 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (Spec text (Z.land moves 1)) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full ( &( "stack" ) ) 100005)
) ∨
(
forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Int) (reduced)))) (PreH9 : ((0 : Int) <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves)))) (PreH12 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH13 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (Spec text (Z.land moves 1)) ”
  &&  (charArray.undef_full ( &( "stack" ) ) 100005)
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Int) (reduced)))) (PreH9 : ((0 : Int) <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves)))) (PreH12 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH13 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (Spec text (Z.land moves 1)) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Int) (reduced)))) (PreH9 : ((0 : Int) <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves)))) (PreH12 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH13 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  (charArray.undef_full ( &( "stack" ) ) 100005)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Int) (reduced)))) (PreH9 : ((0 : Int) <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves)))) (PreH12 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (i = (top + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (top ≠ (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (i = (top + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves) ” &&
  “ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "stack" ) ) + ((top - 1) * sizeof(CHAR)))) # Char |-> ((Znth (top - 1) reduced (0 : Int))))
  ** (charArray.missing_i ( &( "stack" ) ) (top - 1) (0 : Int) top reduced)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (top ≠ (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (i = (top + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves) ” &&
  “ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (top = (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (i = (top + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves) ” &&
  “ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : (top = (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Int) (reduced)))) (PreH10 : ((0 : Int) <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves)))) (PreH13 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH14 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ (top = (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (i = (top + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves) ” &&
  “ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "stack" ) ) + (top * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (top ≠ (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (i = (top + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves) ” &&
  “ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (reduced : (List Int)) (i : Int) (top : Int) (moves : Int) ,
forall (PreH1 : ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (top ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Int) (reduced)))) (PreH11 : ((0 : Int) <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves)))) (PreH14 : (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves)) (PreH15 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)
  ** (charArray.undef_seg ( &( "stack" ) ) top 100005)
|--
  “ ((Znth (top - 1) reduced (0 : Int)) ≠ (Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (top ≠ (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= top) ” &&
  “ (top <= i) ” &&
  “ (top = ((@Zlength Int) (reduced))) ” &&
  “ ((0 : Int) <= moves) ” &&
  “ (moves <= i) ” &&
  “ (i = (top + (2 * moves))) ” &&
  “ (PrefixGameState ((@sublist Int) ((0 : Int)) (i) (text)) reduced moves) ” &&
  “ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "stack" ) ) + (top * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg ( &( "stack" ) ) (top + 1) 100005)
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stack" ) ) top reduced)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_goal
