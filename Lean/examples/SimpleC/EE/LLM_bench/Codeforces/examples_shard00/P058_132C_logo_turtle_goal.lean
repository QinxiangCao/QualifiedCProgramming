import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_lib

import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P058_132C_logo_turtle_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "W" ) )) # Int |->_)
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (((2 * retval) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * retval) + 1)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "W" ) )) # Int |->_)
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((2 * retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * retval)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "W" ) )) # Int |->_)
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "W" ) )) # Int |->_)
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((changes + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (changes + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  ((( &( "dp" ) )) # Ptr |->_)
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval = ((@Zlength Int) (commands)))) (PreH3 : (1 <= ((@Zlength Int) (commands)))) (PreH4 : (((@Zlength Int) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH8 : (changes = n)) ,
  ((( &( "ndp" ) )) # Ptr |->_)
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((changes + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (changes + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval = ((@Zlength Int) (commands)))) (PreH3 : (1 <= ((@Zlength Int) (commands)))) (PreH4 : (((@Zlength Int) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH8 : (changes = n)) ,
  ((( &( "ndp" ) )) # Ptr |->_)
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval = ((@Zlength Int) (commands)))) (PreH3 : (1 <= ((@Zlength Int) (commands)))) (PreH4 : (((@Zlength Int) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH8 : (changes = n)) ,
  ((( &( "ndp" ) )) # Ptr |->_)
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval = ((@Zlength Int) (commands)))) (PreH3 : (1 <= ((@Zlength Int) (commands)))) (PreH4 : (((@Zlength Int) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH8 : (changes = n)) ,
  ((( &( "ndp" ) )) # Ptr |->_)
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((((0 : Int) * 2) + (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) * 2) + (0 : Int))) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (((0 : Int) * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) * 2)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@replace_Znth Int) ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval)) (1) (((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))))
  ** (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** ((( &( "ndp" ) )) # Ptr |-> (retval_3))
  ** ((( &( "dp" ) )) # Ptr |-> (retval_2))
  ** ((( &( "O" ) )) # Int |-> (retval))
  ** ((( &( "W" ) )) # Int |-> (((2 * retval) + 1)))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((changes + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (changes + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * W))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (changes + 1))) (PreH15 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c) * W) next_table)) ,
  ((( &( "dir" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < len)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= changes)) (PreH14 : ((0 : Int) <= dir)) (PreH15 : (dir <= 2)) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((((c * 2) + dir) * W) + pos) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c * 2) + dir) * W) + pos)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((c * 2) + dir) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c * 2) + dir) * W)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((c * 2) + dir) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c * 2) + dir)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c * 2)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) ,
  ((( &( "flip" ) )) # Int |->_)
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < len)) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= changes)) (PreH14 : ((0 : Int) <= dir)) (PreH15 : (dir < 2)) (PreH16 : ((0 : Int) <= pos)) (PreH17 : (pos < W)) (PreH18 : ((0 : Int) <= flip)) (PreH19 : (flip <= 2)) (PreH20 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH21 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands i changes current_table)) (PreH27 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip <= 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos < W)) (PreH19 : ((0 : Int) <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH22 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH23 : (dp ≠ (0 : Int))) (PreH24 : (ndp ≠ (0 : Int))) (PreH25 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH26 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH27 : (TurtleLayerMeaning commands i changes current_table)) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + flip)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) <= changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH30 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (70 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 70) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) <= changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH30 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir = (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + (-1))) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir = (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir = (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + (-1))) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir = (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.lxor dir 1))) (PreH2 : ((Z.lxor dir 1) < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (dir <= INT_MAX)) (PreH5 : (c <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (W <= INT_MAX)) (PreH9 : (len <= INT_MAX)) (PreH10 : (changes <= INT_MAX)) (PreH11 : (pos <= INT_MAX)) (PreH12 : (flip >= INT_MIN)) (PreH13 : (dir >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (O >= INT_MIN)) (PreH17 : (W >= INT_MIN)) (PreH18 : (len >= INT_MIN)) (PreH19 : (changes >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.lxor dir 1))) (PreH2 : ((Z.lxor dir 1) < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (dir <= INT_MAX)) (PreH5 : (c <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (W <= INT_MAX)) (PreH9 : (len <= INT_MAX)) (PreH10 : (changes <= INT_MAX)) (PreH11 : (pos <= INT_MAX)) (PreH12 : (flip >= INT_MIN)) (PreH13 : (dir >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (O >= INT_MIN)) (PreH17 : (W >= INT_MIN)) (PreH18 : (len >= INT_MIN)) (PreH19 : (changes >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + (-1)) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + (-1)) >= INT_MIN)) (PreH23 : (dir ≠ (0 : Int))) (PreH24 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH25 : ((c + flip) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Int) (commands)))) (PreH29 : (W = ((2 * len) + 1))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < len)) (PreH38 : ((0 : Int) <= c)) (PreH39 : (c <= changes)) (PreH40 : ((0 : Int) <= dir)) (PreH41 : (dir < 2)) (PreH42 : ((0 : Int) <= pos)) (PreH43 : (pos < W)) (PreH44 : ((0 : Int) <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH47 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH48 : (dp ≠ (0 : Int))) (PreH49 : (ndp ≠ (0 : Int))) (PreH50 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH51 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH52 : (TurtleLayerMeaning commands i changes current_table)) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH54 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + 1) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + 1) >= INT_MIN)) (PreH23 : (dir = (0 : Int))) (PreH24 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH25 : ((c + flip) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Int) (commands)))) (PreH29 : (W = ((2 * len) + 1))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < len)) (PreH38 : ((0 : Int) <= c)) (PreH39 : (c <= changes)) (PreH40 : ((0 : Int) <= dir)) (PreH41 : (dir < 2)) (PreH42 : ((0 : Int) <= pos)) (PreH43 : (pos < W)) (PreH44 : ((0 : Int) <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH47 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH48 : (dp ≠ (0 : Int))) (PreH49 : (ndp ≠ (0 : Int))) (PreH50 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH51 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH52 : (TurtleLayerMeaning commands i changes current_table)) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH54 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + (-1)) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + (-1)) >= INT_MIN)) (PreH23 : (dir ≠ (0 : Int))) (PreH24 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH25 : ((c + flip) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Int) (commands)))) (PreH29 : (W = ((2 * len) + 1))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < len)) (PreH38 : ((0 : Int) <= c)) (PreH39 : (c <= changes)) (PreH40 : ((0 : Int) <= dir)) (PreH41 : (dir < 2)) (PreH42 : ((0 : Int) <= pos)) (PreH43 : (pos < W)) (PreH44 : ((0 : Int) <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH47 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH48 : (dp ≠ (0 : Int))) (PreH49 : (ndp ≠ (0 : Int))) (PreH50 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH51 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH52 : (TurtleLayerMeaning commands i changes current_table)) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH54 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + 1) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + 1) >= INT_MIN)) (PreH23 : (dir = (0 : Int))) (PreH24 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH25 : ((c + flip) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Int) (commands)))) (PreH29 : (W = ((2 * len) + 1))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i < len)) (PreH38 : ((0 : Int) <= c)) (PreH39 : (c <= changes)) (PreH40 : ((0 : Int) <= dir)) (PreH41 : (dir < 2)) (PreH42 : ((0 : Int) <= pos)) (PreH43 : (pos < W)) (PreH44 : ((0 : Int) <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH47 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH48 : (dp ≠ (0 : Int))) (PreH49 : (ndp ≠ (0 : Int))) (PreH50 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH51 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH52 : (TurtleLayerMeaning commands i changes current_table)) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH54 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((0 : Int) <= (Z.lxor dir 1))) (PreH3 : ((Z.lxor dir 1) < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : (pos <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (dir >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (O >= INT_MIN)) (PreH18 : (W >= INT_MIN)) (PreH19 : (len >= INT_MIN)) (PreH20 : (changes >= INT_MIN)) (PreH21 : (pos >= INT_MIN)) (PreH22 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH23 : ((c + flip) <= changes)) (PreH24 : (flip <= 1)) (PreH25 : (changes = n)) (PreH26 : (len = ((@Zlength Int) (commands)))) (PreH27 : (W = ((2 * len) + 1))) (PreH28 : (O = len)) (PreH29 : (1 <= len)) (PreH30 : (len <= 100)) (PreH31 : (1 <= changes)) (PreH32 : (changes <= 50)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH34 : ((0 : Int) <= i)) (PreH35 : (i < len)) (PreH36 : ((0 : Int) <= c)) (PreH37 : (c <= changes)) (PreH38 : ((0 : Int) <= dir)) (PreH39 : (dir < 2)) (PreH40 : ((0 : Int) <= pos)) (PreH41 : (pos < W)) (PreH42 : ((0 : Int) <= flip)) (PreH43 : (flip <= 2)) (PreH44 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH45 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH46 : (dp ≠ (0 : Int))) (PreH47 : (ndp ≠ (0 : Int))) (PreH48 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH49 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH50 : (TurtleLayerMeaning commands i changes current_table)) (PreH51 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH52 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((0 : Int) <= (Z.lxor dir 1))) (PreH3 : ((Z.lxor dir 1) < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : (pos <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (dir >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (O >= INT_MIN)) (PreH18 : (W >= INT_MIN)) (PreH19 : (len >= INT_MIN)) (PreH20 : (changes >= INT_MIN)) (PreH21 : (pos >= INT_MIN)) (PreH22 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH23 : ((c + flip) <= changes)) (PreH24 : (flip <= 1)) (PreH25 : (changes = n)) (PreH26 : (len = ((@Zlength Int) (commands)))) (PreH27 : (W = ((2 * len) + 1))) (PreH28 : (O = len)) (PreH29 : (1 <= len)) (PreH30 : (len <= 100)) (PreH31 : (1 <= changes)) (PreH32 : (changes <= 50)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH34 : ((0 : Int) <= i)) (PreH35 : (i < len)) (PreH36 : ((0 : Int) <= c)) (PreH37 : (c <= changes)) (PreH38 : ((0 : Int) <= dir)) (PreH39 : (dir < 2)) (PreH40 : ((0 : Int) <= pos)) (PreH41 : (pos < W)) (PreH42 : ((0 : Int) <= flip)) (PreH43 : (flip <= 2)) (PreH44 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH45 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH46 : (dp ≠ (0 : Int))) (PreH47 : (ndp ≠ (0 : Int))) (PreH48 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH49 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH50 : (TurtleLayerMeaning commands i changes current_table)) (PreH51 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH52 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + 1) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + 1) >= INT_MIN)) (PreH24 : (dir = (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + 1) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + 1) >= INT_MIN)) (PreH24 : (dir = (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) >= W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) >= W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos >= W)) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH24 : ((c + flip) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Int) (commands)))) (PreH28 : (W = ((2 * len) + 1))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH35 : ((0 : Int) <= i)) (PreH36 : (i < len)) (PreH37 : ((0 : Int) <= c)) (PreH38 : (c <= changes)) (PreH39 : ((0 : Int) <= dir)) (PreH40 : (dir < 2)) (PreH41 : ((0 : Int) <= pos)) (PreH42 : (pos < W)) (PreH43 : ((0 : Int) <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH46 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH47 : (dp ≠ (0 : Int))) (PreH48 : (ndp ≠ (0 : Int))) (PreH49 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH50 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH51 : (TurtleLayerMeaning commands i changes current_table)) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH53 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos >= W)) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH24 : ((c + flip) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Int) (commands)))) (PreH28 : (W = ((2 * len) + 1))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH35 : ((0 : Int) <= i)) (PreH36 : (i < len)) (PreH37 : ((0 : Int) <= c)) (PreH38 : (c <= changes)) (PreH39 : ((0 : Int) <= dir)) (PreH40 : (dir < 2)) (PreH41 : ((0 : Int) <= pos)) (PreH42 : (pos < W)) (PreH43 : ((0 : Int) <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH46 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH47 : (dp ≠ (0 : Int))) (PreH48 : (ndp ≠ (0 : Int))) (PreH49 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH50 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH51 : (TurtleLayerMeaning commands i changes current_table)) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH53 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ False ”

noncomputable def solver_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((((c + flip) * 2) + dir) * W) + (pos + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((c + flip) * 2) + dir) * W) + (pos + 1))) ”

noncomputable def solver_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1)))) ”

noncomputable def solver_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((((c + flip) * 2) + dir) * W) + (pos + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((c + flip) * 2) + dir) * W) + (pos + 1))) ”

noncomputable def solver_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1)))) ”

noncomputable def solver_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) ”

noncomputable def solver_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) ”

noncomputable def solver_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((((c + flip) * 2) + dir) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c + flip) * 2) + dir) * W)) ”

noncomputable def solver_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((((c + flip) * 2) + dir) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c + flip) * 2) + dir) * W)) ”

noncomputable def solver_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((((c + flip) * 2) + dir) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c + flip) * 2) + dir) * W)) ”

noncomputable def solver_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((((c + flip) * 2) + dir) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c + flip) * 2) + dir) * W)) ”

noncomputable def solver_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((((c + flip) * 2) + (Z.lxor dir 1)) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c + flip) * 2) + (Z.lxor dir 1)) * W)) ”

noncomputable def solver_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((((c + flip) * 2) + (Z.lxor dir 1)) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c + flip) * 2) + (Z.lxor dir 1)) * W)) ”

noncomputable def solver_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((c + flip) * 2) + dir) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c + flip) * 2) + dir)) ”

noncomputable def solver_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((c + flip) * 2) + dir) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c + flip) * 2) + dir)) ”

noncomputable def solver_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((c + flip) * 2) + dir) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c + flip) * 2) + dir)) ”

noncomputable def solver_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((c + flip) * 2) + dir) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c + flip) * 2) + dir)) ”

noncomputable def solver_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((c + flip) * 2) + (Z.lxor dir 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c + flip) * 2) + (Z.lxor dir 1))) ”

noncomputable def solver_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((((c + flip) * 2) + (Z.lxor dir 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c + flip) * 2) + (Z.lxor dir 1))) ”

noncomputable def solver_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((c + flip) * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c + flip) * 2)) ”

noncomputable def solver_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((c + flip) * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c + flip) * 2)) ”

noncomputable def solver_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((c + flip) * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c + flip) * 2)) ”

noncomputable def solver_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((c + flip) * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c + flip) * 2)) ”

noncomputable def solver_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((c + flip) * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c + flip) * 2)) ”

noncomputable def solver_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (((c + flip) * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c + flip) * 2)) ”

noncomputable def solver_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + flip)) ”

noncomputable def solver_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + flip)) ”

noncomputable def solver_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + flip)) ”

noncomputable def solver_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + flip)) ”

noncomputable def solver_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + flip)) ”

noncomputable def solver_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + flip)) ”

noncomputable def solver_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_111 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_112 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_113 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_114 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_115 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_116 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + (-1)))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_117 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + (-1)))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_118 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + 1))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_119 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + 1))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_120 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + (-1)))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_121 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + (-1)))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_122 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + 1))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_123 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + 1))) (1) (next_table)))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_124 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_125 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_126 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_127 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_128 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_129 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_130 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_131 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_132 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((flip + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (flip + 1)) ”

noncomputable def solver_safety_wit_133 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_134 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos < W)) (PreH19 : ((0 : Int) <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH22 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH23 : (dp ≠ (0 : Int))) (PreH24 : (ndp ≠ (0 : Int))) (PreH25 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH26 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH27 : (TurtleLayerMeaning commands i changes current_table)) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def solver_safety_wit_135 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos < W)) (PreH19 : ((0 : Int) <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH22 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH23 : (dp ≠ (0 : Int))) (PreH24 : (ndp ≠ (0 : Int))) (PreH25 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH26 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH27 : (TurtleLayerMeaning commands i changes current_table)) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_136 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) = (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def solver_safety_wit_137 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) = (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_138 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH20 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH21 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands i changes current_table)) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((dir + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dir + 1)) ”

noncomputable def solver_safety_wit_139 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH20 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH21 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands i changes current_table)) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_140 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_141 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_142 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH16 : (TurtleLayerMeaning commands i changes current_table)) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1) * 2) * W) * 2) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (ndp))
  ** ((( &( "ndp" ) )) # Ptr |-> (dp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_143 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH16 : (TurtleLayerMeaning commands i changes current_table)) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1) * 2) * W) * 2) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (ndp))
  ** ((( &( "ndp" ) )) # Ptr |-> (dp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_144 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : (dp ≠ (0 : Int))) (PreH11 : (ndp ≠ (0 : Int))) (PreH12 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH13 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH14 : (TurtleLayerMeaning commands len changes final_table)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_145 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : (dp ≠ (0 : Int))) (PreH11 : (ndp ≠ (0 : Int))) (PreH12 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH13 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH14 : (TurtleLayerMeaning commands len changes final_table)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_146 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= (changes + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands len changes final_table)) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((changes - c) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (changes - c)) ”

noncomputable def solver_safety_wit_147 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= (changes + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands len changes final_table)) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_148 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= (changes + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands len changes final_table)) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_149 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_150 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= changes)) (PreH12 : ((0 : Int) <= d)) (PreH13 : (d <= 2)) (PreH14 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= len)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands len changes final_table)) (PreH22 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_151 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_152 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (((((c * 2) + d) * W) + p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((c * 2) + d) * W) + p)) ”

noncomputable def solver_safety_wit_153 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((((c * 2) + d) * W) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((c * 2) + d) * W)) ”

noncomputable def solver_safety_wit_154 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (((c * 2) + d) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c * 2) + d)) ”

noncomputable def solver_safety_wit_155 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((c * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c * 2)) ”

noncomputable def solver_safety_wit_156 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_157 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH36 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int |->_)
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((p - O) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - O)) ”

noncomputable def solver_safety_wit_158 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (retval))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_159 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (retval))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_160 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (retval))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_161 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (retval))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_162 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_163 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_164 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_165 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_166 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH36 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) = (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_167 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH36 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) = (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_168 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d < 2)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= len)) (PreH20 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH21 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands len changes final_table)) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def solver_safety_wit_169 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d < 2)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= len)) (PreH20 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH21 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands len changes final_table)) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_170 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_171 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_172 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) ≠ (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_173 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) ≠ (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@replace_Znth Int) ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval)) (1) (((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))))
  ** (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX current_table : (List Int), EX spare_table : (List Int),
  “ (changes = n) ” &&
  “ (retval = ((@Zlength Int) (commands))) ” &&
  “ (((2 * retval) + 1) = ((2 * retval) + 1)) ” &&
  “ (retval = retval) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < retval)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ ((0 : Int) <= (((changes + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ ((((changes + 1) * 2) * ((2 * retval) + 1)) <= INT_MAX) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ (TurtleLayerMeaning commands (0 : Int) changes current_table) ”
  &&  (charArray.full s (retval + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) current_table)
  ** (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) spare_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  TT && emp 
|--
  “ (TurtleLayerMeaning commands (0 : Int) n ((@replace_Znth Int) ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval)) (1) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * retval) + 1))))))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * retval) + 1)))))) = (((n + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval)) (1) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * retval) + 1)))))))) = (((n + 1) * 2) * ((2 * retval) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (TurtleLayerMeaning commands (0 : Int) n ((@replace_Znth Int) ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval)) (1) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * retval) + 1)))))))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * retval) + 1)))))) = (((n + 1) * 2) * ((2 * retval) + 1)))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval)) (1) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * retval) + 1)))))))) = (((n + 1) * 2) * ((2 * retval) + 1)))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * W))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  EX current_table_2 : (List Int), EX next_table : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (changes + 1)) ” &&
  “ ((0 : Int) <= (((changes + 1) * 2) * W)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((4 * (0 : Int)) * W) next_table) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((4 * (0 : Int)) * ((2 * len) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * len) + 1))))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * len) + 1)))))) = (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  (TurtleNextPrefix commands i n ((4 * (0 : Int)) * ((2 * len) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * len) + 1)))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) ((((n + 1) * 2) * ((2 * len) + 1)))))) = (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (changes + 1))) (PreH15 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c) * W) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes (2 * (((c * 2) + (0 : Int)) * W)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (changes + 1))) (PreH15 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c) * W) next_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * (((c * 2) + (0 : Int)) * ((2 * len) + 1))) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (changes + 1))) (PreH15 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c) * W) next_table)) ,
  (TurtleNextPrefix commands i n (2 * (((c * 2) + (0 : Int)) * ((2 * len) + 1))) next_table)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= W) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ ((0 : Int) <= ((((c * 2) + dir) * W) + (0 : Int))) ” &&
  “ (((((c * 2) + dir) * W) + (0 : Int)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + (0 : Int))) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * ((((c * 2) + dir) * ((2 * len) + 1)) + (0 : Int))) next_table) ” &&
  “ (((((c * 2) + dir) * ((2 * len) + 1)) + (0 : Int)) <= (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  (TurtleNextPrefix commands i n (2 * ((((c * 2) + dir) * ((2 * len) + 1)) + (0 : Int))) next_table)

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  (((((c * 2) + dir) * ((2 * len) + 1)) + (0 : Int)) <= (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos < W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH20 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH21 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands i changes current_table)) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= ((((c * 2) + dir) * W) + pos)) ” &&
  “ (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W)) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (pos < W) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= W) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ ((0 : Int) <= ((((c * 2) + dir) * W) + pos)) ” &&
  “ (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (pos >= INT_MIN)) (PreH10 : (dir >= INT_MIN)) (PreH11 : (c >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (pos < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Int) (commands)))) (PreH20 : (W = ((2 * len) + 1))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i < len)) (PreH29 : ((0 : Int) <= c)) (PreH30 : (c <= changes)) (PreH31 : ((0 : Int) <= dir)) (PreH32 : (dir < 2)) (PreH33 : ((0 : Int) <= pos)) (PreH34 : (pos <= W)) (PreH35 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH36 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH37 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH38 : (dp ≠ (0 : Int))) (PreH39 : (ndp ≠ (0 : Int))) (PreH40 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH41 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH42 : (TurtleLayerMeaning commands i changes current_table)) (PreH43 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  TT && emp 
|--
  “ (((((c * 2) + dir) * ((2 * len) + 1)) + pos) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (pos >= INT_MIN)) (PreH10 : (dir >= INT_MIN)) (PreH11 : (c >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (pos < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Int) (commands)))) (PreH20 : (W = ((2 * len) + 1))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i < len)) (PreH29 : ((0 : Int) <= c)) (PreH30 : (c <= changes)) (PreH31 : ((0 : Int) <= dir)) (PreH32 : (dir < 2)) (PreH33 : ((0 : Int) <= pos)) (PreH34 : (pos <= W)) (PreH35 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH36 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH37 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH38 : (dp ≠ (0 : Int))) (PreH39 : (ndp ≠ (0 : Int))) (PreH40 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH41 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH42 : (TurtleLayerMeaning commands i changes current_table)) (PreH43 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  (((((c * 2) + dir) * ((2 * len) + 1)) + pos) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (0 : Int)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (0 : Int)) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (0 : Int)) next_table)

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (Z.lxor dir 1)) ” &&
  “ ((Z.lxor dir 1) < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((Z.lxor dir 1) < 2) ” &&
  “ ((0 : Int) <= (Z.lxor dir 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip ≠ (0 : Int))) ,
  ((Z.lxor dir 1) < 2)

noncomputable def solver_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.lxor dir 1))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH2 : ((c + flip) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Int) (commands)))) (PreH6 : (W = ((2 * len) + 1))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < len)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= changes)) (PreH17 : ((0 : Int) <= dir)) (PreH18 : (dir < 2)) (PreH19 : ((0 : Int) <= pos)) (PreH20 : (pos < W)) (PreH21 : ((0 : Int) <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH24 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH25 : (dp ≠ (0 : Int))) (PreH26 : (ndp ≠ (0 : Int))) (PreH27 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH28 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH29 : (TurtleLayerMeaning commands i changes current_table)) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH31 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (Z.lxor dir 1)) ” &&
  “ ((Z.lxor dir 1) < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ ((Z.lxor dir 1) < 2) ” &&
  “ ((0 : Int) <= (Z.lxor dir 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip = (0 : Int))) ,
  ((Z.lxor dir 1) < 2)

noncomputable def solver_entail_wit_7_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH22 : ((c + flip) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Int) (commands)))) (PreH26 : (W = ((2 * len) + 1))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i < len)) (PreH35 : ((0 : Int) <= c)) (PreH36 : (c <= changes)) (PreH37 : ((0 : Int) <= dir)) (PreH38 : (dir < 2)) (PreH39 : ((0 : Int) <= pos)) (PreH40 : (pos < W)) (PreH41 : ((0 : Int) <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH44 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH45 : (dp ≠ (0 : Int))) (PreH46 : (ndp ≠ (0 : Int))) (PreH47 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH48 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH49 : (TurtleLayerMeaning commands i changes current_table)) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH51 : (flip = (0 : Int))) ,
  ((0 : Int) <= (Z.lxor dir 1))

noncomputable def solver_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + (-1)) >= INT_MIN) ” &&
  “ (dir ≠ (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)

noncomputable def solver_entail_wit_7_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir = (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip ≠ (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + 1) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + 1) >= INT_MIN) ” &&
  “ (dir = (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)

noncomputable def solver_entail_wit_7_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir ≠ (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + (-1)) >= INT_MIN) ” &&
  “ (dir ≠ (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)

noncomputable def solver_entail_wit_7_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir = (0 : Int))) (PreH2 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH3 : ((c + flip) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Int) (commands)))) (PreH7 : (W = ((2 * len) + 1))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < len)) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= changes)) (PreH18 : ((0 : Int) <= dir)) (PreH19 : (dir < 2)) (PreH20 : ((0 : Int) <= pos)) (PreH21 : (pos < W)) (PreH22 : ((0 : Int) <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH25 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH26 : (dp ≠ (0 : Int))) (PreH27 : (ndp ≠ (0 : Int))) (PreH28 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH29 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH30 : (TurtleLayerMeaning commands i changes current_table)) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH32 : (flip = (0 : Int))) ,
  ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + 1) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + 1) >= INT_MIN) ” &&
  “ (dir = (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos < W)) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH24 : ((c + flip) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Int) (commands)))) (PreH28 : (W = ((2 * len) + 1))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH35 : ((0 : Int) <= i)) (PreH36 : (i < len)) (PreH37 : ((0 : Int) <= c)) (PreH38 : (c <= changes)) (PreH39 : ((0 : Int) <= dir)) (PreH40 : (dir < 2)) (PreH41 : ((0 : Int) <= pos)) (PreH42 : (pos < W)) (PreH43 : ((0 : Int) <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH46 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH47 : (dp ≠ (0 : Int))) (PreH48 : (ndp ≠ (0 : Int))) (PreH49 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH50 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH51 : (TurtleLayerMeaning commands i changes current_table)) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH53 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) ” &&
  “ ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W)) ” &&
  “ (pos < W) ” &&
  “ (pos >= (0 : Int)) ” &&
  “ ((0 : Int) <= (Z.lxor dir 1)) ” &&
  “ ((Z.lxor dir 1) < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (84))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((((((c + flip) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  ((((((c + flip) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos < W)) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH24 : ((c + flip) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Int) (commands)))) (PreH28 : (W = ((2 * len) + 1))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH35 : ((0 : Int) <= i)) (PreH36 : (i < len)) (PreH37 : ((0 : Int) <= c)) (PreH38 : (c <= changes)) (PreH39 : ((0 : Int) <= dir)) (PreH40 : (dir < 2)) (PreH41 : ((0 : Int) <= pos)) (PreH42 : (pos < W)) (PreH43 : ((0 : Int) <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH46 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH47 : (dp ≠ (0 : Int))) (PreH48 : (ndp ≠ (0 : Int))) (PreH49 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH50 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH51 : (TurtleLayerMeaning commands i changes current_table)) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH53 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) ” &&
  “ ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W)) ” &&
  “ (pos < W) ” &&
  “ (pos >= (0 : Int)) ” &&
  “ ((0 : Int) <= (Z.lxor dir 1)) ” &&
  “ ((Z.lxor dir 1) < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> ((Z.lxor dir 1)))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> (pos))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ ((((((c + (0 : Int)) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  ((((((c + (0 : Int)) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_8_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1)))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + (-1)) < W) ” &&
  “ ((pos + (-1)) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + (-1)) >= INT_MIN) ” &&
  “ (dir ≠ (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((((((c + flip) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1))) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  ((((((c + flip) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1))) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_8_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + 1) < W) ” &&
  “ ((pos + 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + 1) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + 1) >= INT_MIN) ” &&
  “ (dir = (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> (70))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((((((c + flip) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1)) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  ((((((c + flip) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1)) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_8_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1)))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + (-1)) < W) ” &&
  “ ((pos + (-1)) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + (-1)) >= INT_MIN) ” &&
  “ (dir ≠ (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + (-1))))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ ((((((c + (0 : Int)) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1))) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < W)) (PreH2 : ((pos + (-1)) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1)) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1)) >= INT_MIN)) (PreH25 : (dir ≠ (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  ((((((c + (0 : Int)) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1))) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_8_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + 1) < W) ” &&
  “ ((pos + 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + 1) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + 1) >= INT_MIN) ” &&
  “ (dir = (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "flip" ) )) # Int |-> (flip))
  ** ((( &( "nd" ) )) # Int |-> (dir))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "np" ) )) # Int |-> ((pos + 1)))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "cmd" ) )) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dir" ) )) # Int |-> (dir))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ ((((((c + (0 : Int)) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1)) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) < W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  ((((((c + (0 : Int)) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1)) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) (1) (next_table)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table)))

noncomputable def solver_entail_wit_9_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) (1) (next_table)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) ((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) ((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table)))

noncomputable def solver_entail_wit_9_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (Z.lxor dir 1)) * ((2 * len) + 1)) + pos)) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + (-1)))) (1) (next_table)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((((c + flip) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table)))

noncomputable def solver_entail_wit_9_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((((c + flip) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_9_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + 1))) (1) (next_table)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + (flip + 1)) ((@replace_Znth Int) ((((((c + flip) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((((c + flip) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + (flip + 1)) ((@replace_Znth Int) ((((((c + flip) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table)))

noncomputable def solver_entail_wit_9_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((((c + flip) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_9_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + (-1)))) (1) (next_table)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) ((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) ((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table)))

noncomputable def solver_entail_wit_9_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + dir) * ((2 * len) + 1)) + (pos + (-1)))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_9_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (ucharArray.full ndp (((changes + 1) * 2) * W) ((@replace_Znth Int) ((((((c + flip) * 2) + dir) * W) + (pos + 1))) (1) (next_table)))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) ((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) ((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table)))

noncomputable def solver_entail_wit_9_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((((c + (0 : Int)) * 2) + (0 : Int)) * ((2 * len) + 1)) + (pos + 1))) (1) (next_table)))) = (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_9_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) next_table)

noncomputable def solver_entail_wit_9_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + (-1)) < (0 : Int))) (PreH2 : ((0 : Int) <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1)) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1)) >= INT_MIN)) (PreH24 : (dir ≠ (0 : Int))) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) next_table)

noncomputable def solver_entail_wit_9_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + (flip + 1)) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip ≠ (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + (flip + 1)) next_table)

noncomputable def solver_entail_wit_9_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((pos + 1) >= W)) (PreH2 : ((pos + 1) >= (0 : Int))) (PreH3 : ((0 : Int) <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1) >= INT_MIN)) (PreH25 : (dir = (0 : Int))) (PreH26 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH27 : ((c + flip) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Int) (commands)))) (PreH31 : (W = ((2 * len) + 1))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH38 : ((0 : Int) <= i)) (PreH39 : (i < len)) (PreH40 : ((0 : Int) <= c)) (PreH41 : (c <= changes)) (PreH42 : ((0 : Int) <= dir)) (PreH43 : (dir < 2)) (PreH44 : ((0 : Int) <= pos)) (PreH45 : (pos < W)) (PreH46 : ((0 : Int) <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH49 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH50 : (dp ≠ (0 : Int))) (PreH51 : (ndp ≠ (0 : Int))) (PreH52 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH53 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH54 : (TurtleLayerMeaning commands i changes current_table)) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH56 : (flip = (0 : Int))) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + (0 : Int)) * ((2 * len) + 1)) + pos)) + ((0 : Int) + 1)) next_table)

noncomputable def solver_entail_wit_9_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= (flip + 1)) ” &&
  “ ((flip + 1) <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table_2 (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + (flip + 1)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  (TurtleNextPrefix commands i n ((2 * ((((c * 2) + dir) * ((2 * len) + 1)) + pos)) + (flip + 1)) next_table)

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos < W)) (PreH19 : ((0 : Int) <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH22 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH23 : (dp ≠ (0 : Int))) (PreH24 : (ndp ≠ (0 : Int))) (PreH25 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH26 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH27 : (TurtleLayerMeaning commands i changes current_table)) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= W) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ ((0 : Int) <= ((((c * 2) + dir) * W) + (pos + 1))) ” &&
  “ (((((c * 2) + dir) * W) + (pos + 1)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + (pos + 1))) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos < W)) (PreH19 : ((0 : Int) <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH22 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH23 : (dp ≠ (0 : Int))) (PreH24 : (ndp ≠ (0 : Int))) (PreH25 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH26 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH27 : (TurtleLayerMeaning commands i changes current_table)) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * ((((c * 2) + dir) * ((2 * len) + 1)) + (pos + 1))) next_table) ” &&
  “ (((((c * 2) + dir) * ((2 * len) + 1)) + (pos + 1)) <= (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos < W)) (PreH19 : ((0 : Int) <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH22 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH23 : (dp ≠ (0 : Int))) (PreH24 : (ndp ≠ (0 : Int))) (PreH25 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH26 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH27 : (TurtleLayerMeaning commands i changes current_table)) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  (TurtleNextPrefix commands i n (2 * ((((c * 2) + dir) * ((2 * len) + 1)) + (pos + 1))) next_table)

noncomputable def solver_entail_wit_10_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos < W)) (PreH19 : ((0 : Int) <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH22 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH23 : (dp ≠ (0 : Int))) (PreH24 : (ndp ≠ (0 : Int))) (PreH25 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH26 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH27 : (TurtleLayerMeaning commands i changes current_table)) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  (((((c * 2) + dir) * ((2 * len) + 1)) + (pos + 1)) <= (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) = (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= W) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ ((0 : Int) <= ((((c * 2) + dir) * W) + (pos + 1))) ” &&
  “ (((((c * 2) + dir) * W) + (pos + 1)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + (pos + 1))) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * ((((c * 2) + dir) * ((2 * len) + 1)) + (pos + 1))) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) (PreH36 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) = (0 : Int))) ,
  (TurtleNextPrefix commands i n (2 * ((((c * 2) + dir) * ((2 * len) + 1)) + (pos + 1))) next_table)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH20 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH21 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands i changes current_table)) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= (dir + 1)) ” &&
  “ ((dir + 1) <= 2) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes (2 * (((c * 2) + (dir + 1)) * W)) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH20 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH21 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands i changes current_table)) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * (((c * 2) + (dir + 1)) * ((2 * len) + 1))) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir < 2)) (PreH17 : ((0 : Int) <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH20 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH21 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands i changes current_table)) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  (TurtleNextPrefix commands i n (2 * (((c * 2) + (dir + 1)) * ((2 * len) + 1))) next_table)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= (changes + 1)) ” &&
  “ ((0 : Int) <= (((changes + 1) * 2) * W)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((4 * (c + 1)) * W) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((4 * (c + 1)) * ((2 * len) + 1)) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= changes)) (PreH15 : ((0 : Int) <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands i changes current_table)) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2) + dir) * W)) next_table)) ,
  (TurtleNextPrefix commands i n ((4 * (c + 1)) * ((2 * len) + 1)) next_table)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (changes + 1))) (PreH15 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c) * W) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX next_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table_2) ” &&
  “ (TurtleNextPrefix commands i changes ((((changes + 1) * 2) * W) * 2) next_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (changes + 1))) (PreH15 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c) * W) next_table)) ,
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((((n + 1) * 2) * ((2 * len) + 1)) * 2) next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < len)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c <= (changes + 1))) (PreH15 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH16 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH17 : (dp ≠ (0 : Int))) (PreH18 : (ndp ≠ (0 : Int))) (PreH19 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH20 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH21 : (TurtleLayerMeaning commands i changes current_table)) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c) * W) next_table)) ,
  (TurtleNextPrefix commands i n ((((n + 1) * 2) * ((2 * len) + 1)) * 2) next_table)

noncomputable def solver_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH16 : (TurtleLayerMeaning commands i changes current_table)) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1) * 2) * W) * 2) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  EX current_table_2 : (List Int), EX spare_table : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= (((changes + 1) * 2) * W)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands (i + 1) changes current_table_2) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) current_table_2)
  ** (ucharArray.full dp (((changes + 1) * 2) * W) spare_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH16 : (TurtleLayerMeaning commands i changes current_table)) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1) * 2) * W) * 2) next_table)) ,
  TT && emp 
|--
  “ (TurtleLayerMeaning commands (i + 1) n next_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH16 : (TurtleLayerMeaning commands i changes current_table)) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1) * 2) * W) * 2) next_table)) ,
  (TurtleLayerMeaning commands (i + 1) n next_table)

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  TT && emp 
|--
  “ (TurtleLayerMeaning commands len n current_table) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  (TurtleLayerMeaning commands len n current_table)

noncomputable def solver_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : (dp ≠ (0 : Int))) (PreH11 : (ndp ≠ (0 : Int))) (PreH12 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH13 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH14 : (TurtleLayerMeaning commands len changes final_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (changes + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes (((0 : Int) * 2) * W) (0 : Int)) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : (dp ≠ (0 : Int))) (PreH11 : (ndp ≠ (0 : Int))) (PreH12 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH13 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH14 : (TurtleLayerMeaning commands len changes final_table)) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((0 : Int) * 2) * ((2 * len) + 1)) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : (dp ≠ (0 : Int))) (PreH11 : (ndp ≠ (0 : Int))) (PreH12 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH13 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH14 : (TurtleLayerMeaning commands len changes final_table)) ,
  (TurtleAnswerPrefix commands n (((0 : Int) * 2) * ((2 * len) + 1)) (0 : Int))

noncomputable def solver_entail_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes (((c * 2) + (0 : Int)) * W) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c * 2) + (0 : Int)) * ((2 * len) + 1)) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  (TurtleAnswerPrefix commands n (((c * 2) + (0 : Int)) * ((2 * len) + 1)) ans)

noncomputable def solver_entail_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + (0 : Int))) ” &&
  “ (((((c * 2) + d) * W) + (0 : Int)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + (0 : Int)) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (0 : Int)) ans) ” &&
  “ (((((c * 2) + d) * ((2 * len) + 1)) + (0 : Int)) <= (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (0 : Int)) ans)

noncomputable def solver_entail_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  (((((c * 2) + d) * ((2 * len) + 1)) + (0 : Int)) <= (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (p < W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d < 2)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= len)) (PreH20 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH21 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands len changes final_table)) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= ((((c * 2) + d) * W) + p)) ” &&
  “ (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W)) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (p < W) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + p)) ” &&
  “ (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "changes" ) )) # Int |-> (changes))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "O" ) )) # Int |-> (O))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (p <= INT_MAX)) (PreH3 : (d <= INT_MAX)) (PreH4 : (c <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (d >= INT_MIN)) (PreH12 : (c >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (p < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Int) (commands)))) (PreH20 : (W = ((2 * len) + 1))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= changes)) (PreH29 : ((0 : Int) <= d)) (PreH30 : (d < 2)) (PreH31 : ((0 : Int) <= p)) (PreH32 : (p <= W)) (PreH33 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH34 : ((0 : Int) <= ans)) (PreH35 : (ans <= len)) (PreH36 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH37 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH38 : (dp ≠ (0 : Int))) (PreH39 : (ndp ≠ (0 : Int))) (PreH40 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH41 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH42 : (TurtleLayerMeaning commands len changes final_table)) (PreH43 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  TT && emp 
|--
  “ (((((c * 2) + d) * ((2 * len) + 1)) + p) < (((n + 1) * 2) * ((2 * len) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (p <= INT_MAX)) (PreH3 : (d <= INT_MAX)) (PreH4 : (c <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (d >= INT_MIN)) (PreH12 : (c >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (p < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Int) (commands)))) (PreH20 : (W = ((2 * len) + 1))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= changes)) (PreH29 : ((0 : Int) <= d)) (PreH30 : (d < 2)) (PreH31 : ((0 : Int) <= p)) (PreH32 : (p <= W)) (PreH33 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH34 : ((0 : Int) <= ans)) (PreH35 : (ans <= len)) (PreH36 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH37 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH38 : (dp ≠ (0 : Int))) (PreH39 : (ndp ≠ (0 : Int))) (PreH40 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH41 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH42 : (TurtleLayerMeaning commands len changes final_table)) (PreH43 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  (((((c * 2) + d) * ((2 * len) + 1)) + p) < (((n + 1) * 2) * ((2 * len) + 1)))

noncomputable def solver_entail_wit_20_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + (p + 1))) ” &&
  “ (((((c * 2) + d) * W) + (p + 1)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + (p + 1)) retval) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) (p - len)) ”
  &&  emp
)

noncomputable def solver_entail_wit_20_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) (p - len))

noncomputable def solver_entail_wit_20_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + (p + 1))) ” &&
  “ (((((c * 2) + d) * W) + (p + 1)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + (p + 1)) retval) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) (-(p - len))) ”
  &&  emp
)

noncomputable def solver_entail_wit_20_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval > ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) (-(p - len)))

noncomputable def solver_entail_wit_20_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + (p + 1))) ” &&
  “ (((((c * 2) + d) * W) + (p + 1)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + (p + 1)) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_20_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((0 : Int) <= (p - O))) (PreH3 : (retval = (p - O))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) ans)

noncomputable def solver_entail_wit_20_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + (p + 1))) ” &&
  “ (((((c * 2) + d) * W) + (p + 1)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + (p + 1)) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_20_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) (retval : Int) ,
forall (PreH1 : (retval <= ans)) (PreH2 : ((p - O) < (0 : Int))) (PreH3 : (retval = (-(p - O)))) (PreH4 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH5 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Int) (commands)))) (PreH15 : (W = ((2 * len) + 1))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH22 : ((0 : Int) <= c)) (PreH23 : (c <= changes)) (PreH24 : ((0 : Int) <= d)) (PreH25 : (d < 2)) (PreH26 : ((0 : Int) <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH29 : ((0 : Int) <= ans)) (PreH30 : (ans <= len)) (PreH31 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH32 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH33 : (dp ≠ (0 : Int))) (PreH34 : (ndp ≠ (0 : Int))) (PreH35 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH36 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH37 : (TurtleLayerMeaning commands len changes final_table)) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH39 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) ans)

noncomputable def solver_entail_wit_20_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH36 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) = (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + (p + 1))) ” &&
  “ (((((c * 2) + d) * W) + (p + 1)) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + (p + 1)) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH36 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_20_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH36 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) = (0 : Int))) ,
  (TurtleAnswerPrefix commands n ((((c * 2) + d) * ((2 * len) + 1)) + (p + 1)) ans)

noncomputable def solver_entail_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d < 2)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= len)) (PreH20 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH21 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands len changes final_table)) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 2) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes (((c * 2) + (d + 1)) * W) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d < 2)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= len)) (PreH20 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH21 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands len changes final_table)) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c * 2) + (d + 1)) * ((2 * len) + 1)) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d < 2)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= len)) (PreH20 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH21 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH22 : (dp ≠ (0 : Int))) (PreH23 : (ndp ≠ (0 : Int))) (PreH24 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH25 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH26 : (TurtleLayerMeaning commands len changes final_table)) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  (TurtleAnswerPrefix commands n (((c * 2) + (d + 1)) * ((2 * len) + 1)) ans)

noncomputable def solver_entail_wit_22_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= (changes + 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes (((c + 1) * 2) * W) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c + 1) * 2) * ((2 * len) + 1)) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_22_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= changes)) (PreH13 : ((0 : Int) <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp ≠ (0 : Int))) (PreH19 : (ndp ≠ (0 : Int))) (PreH20 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH21 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH22 : (TurtleLayerMeaning commands len changes final_table)) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2) + d) * W) ans)) ,
  (TurtleAnswerPrefix commands n (((c + 1) * 2) * ((2 * len) + 1)) ans)

noncomputable def solver_entail_wit_22_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) ≠ (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= (changes + 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table_2) ” &&
  “ (TurtleAnswerPrefix commands changes (((c + 1) * 2) * W) ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) ≠ (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c + 1) * 2) * ((2 * len) + 1)) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_22_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((Z.land (changes - c) 1) ≠ (0 : Int))) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= (changes + 1))) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp ≠ (0 : Int))) (PreH17 : (ndp ≠ (0 : Int))) (PreH18 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH19 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH20 : (TurtleLayerMeaning commands len changes final_table)) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  (TurtleAnswerPrefix commands n (((c + 1) * 2) * ((2 * len) + 1)) ans)

noncomputable def solver_entail_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= (changes + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands len changes final_table)) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  EX final_table_2 : (List Int), EX spare_table_2 : (List Int),
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table_2)) = (((changes + 1) * 2) * W)) ” &&
  “ (Spec changes commands ans) ”
  &&  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table_2)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table_2)
) ∨
(
forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= (changes + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands len changes final_table)) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  TT && emp 
|--
  “ (Spec n commands ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= (changes + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands len changes final_table)) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2) * W) ans)) ,
  (Spec n commands ans)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH16 : (Spec changes commands ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (Spec n commands ans) ”
  &&  (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH16 : (Spec changes commands ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH16 : (Spec changes commands ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (commands)))) (PreH2 : (((@Zlength Int) (commands)) <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH6 : (changes = n)) ,
  (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= ((@Zlength Int) (commands))) ” &&
  “ (((@Zlength Int) (commands)) < INT_MAX) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84))) ” &&
  “ (1 <= ((@Zlength Int) (commands))) ” &&
  “ (((@Zlength Int) (commands)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84))) ” &&
  “ (changes = n) ”
  &&  (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (commands)))) (PreH2 : (1 <= ((@Zlength Int) (commands)))) (PreH3 : (((@Zlength Int) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH7 : (changes = n)) ,
  (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= (((changes + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ ((((changes + 1) * 2) * ((2 * retval) + 1)) <= INT_MAX) ” &&
  “ ((((changes + 1) * 2) * ((2 * retval) + 1)) = (((changes + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ (1 = 1) ” &&
  “ (retval = ((@Zlength Int) (commands))) ” &&
  “ (1 <= ((@Zlength Int) (commands))) ” &&
  “ (((@Zlength Int) (commands)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84))) ” &&
  “ (changes = n) ”
  &&  (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval = ((@Zlength Int) (commands)))) (PreH3 : (1 <= ((@Zlength Int) (commands)))) (PreH4 : (((@Zlength Int) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH8 : (changes = n)) ,
  (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= (((changes + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ ((((changes + 1) * 2) * ((2 * retval) + 1)) <= INT_MAX) ” &&
  “ ((((changes + 1) * 2) * ((2 * retval) + 1)) = (((changes + 1) * 2) * ((2 * retval) + 1))) ” &&
  “ (1 = 1) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval = ((@Zlength Int) (commands))) ” &&
  “ (1 <= ((@Zlength Int) (commands))) ” &&
  “ (((@Zlength Int) (commands)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84))) ” &&
  “ (changes = n) ”
  &&  (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval = ((@Zlength Int) (commands)))) (PreH4 : (1 <= ((@Zlength Int) (commands)))) (PreH5 : (((@Zlength Int) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84)))) (PreH9 : (changes = n)) ,
  (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** (ucharArray.full retval_2 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval = ((@Zlength Int) (commands))) ” &&
  “ (1 <= ((@Zlength Int) (commands))) ” &&
  “ (((@Zlength Int) (commands)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (commands)))) -> (((Znth i commands (0 : Int)) = 70) ∨ ((Znth i commands (0 : Int)) = 84))) ” &&
  “ (changes = n) ”
  &&  (((retval_2 + ((((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i retval_2 (((((0 : Int) * 2) + (0 : Int)) * ((2 * retval) + 1)) + retval) (0 : Int) (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** (ucharArray.full retval_3 (((changes + 1) * 2) * ((2 * retval) + 1)) ((@repeat_Z Int) ((0 : Int)) ((((changes + 1) * 2) * ((2 * retval) + 1)))))
  ** (charArray.full s (((@Zlength Int) (commands)) + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Int) (commands)))) (PreH4 : (W = ((2 * len) + 1))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= len)) (PreH13 : ((0 : Int) <= (((changes + 1) * 2) * W))) (PreH14 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH15 : (dp ≠ (0 : Int))) (PreH16 : (ndp ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH18 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH19 : (TurtleLayerMeaning commands i changes current_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= (((changes + 1) * 2) * W)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (i < len) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= len) ” &&
  “ ((0 : Int) <= (((changes + 1) * 2) * W)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ”
  &&  (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH2 : (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < len)) (PreH21 : ((0 : Int) <= c)) (PreH22 : (c <= changes)) (PreH23 : ((0 : Int) <= dir)) (PreH24 : (dir < 2)) (PreH25 : ((0 : Int) <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH28 : ((0 : Int) <= ((((c * 2) + dir) * W) + pos))) (PreH29 : (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands i changes current_table)) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= ((((c * 2) + dir) * W) + pos)) ” &&
  “ (((((c * 2) + dir) * W) + pos) < (((changes + 1) * 2) * W)) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (pos < W) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= W) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ ((0 : Int) <= ((((c * 2) + dir) * W) + pos)) ” &&
  “ (((((c * 2) + dir) * W) + pos) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2) + dir) * W) + pos)) next_table) ”
  &&  (((dp + (((((c * 2) + dir) * W) + pos) * sizeof(UCHAR)))) # UChar |-> ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int))))
  ** (ucharArray.missing_i dp ((((c * 2) + dir) * W) + pos) (0 : Int) (((changes + 1) * 2) * W) current_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((c + flip) <= changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Int) (commands)))) (PreH5 : (W = ((2 * len) + 1))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < len)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= changes)) (PreH16 : ((0 : Int) <= dir)) (PreH17 : (dir < 2)) (PreH18 : ((0 : Int) <= pos)) (PreH19 : (pos < W)) (PreH20 : ((0 : Int) <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH23 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH24 : (dp ≠ (0 : Int))) (PreH25 : (ndp ≠ (0 : Int))) (PreH26 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH27 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH28 : (TurtleLayerMeaning commands i changes current_table)) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) ” &&
  “ ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W)) ” &&
  “ (pos < W) ” &&
  “ (pos >= (0 : Int)) ” &&
  “ ((0 : Int) <= (Z.lxor dir 1)) ” &&
  “ ((Z.lxor dir 1) < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  (((ndp + ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ndp (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) (0 : Int) (((changes + 1) * 2) * W) next_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos))) (PreH2 : ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W))) (PreH3 : (pos < W)) (PreH4 : (pos >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH26 : ((c + flip) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Int) (commands)))) (PreH30 : (W = ((2 * len) + 1))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i < len)) (PreH39 : ((0 : Int) <= c)) (PreH40 : (c <= changes)) (PreH41 : ((0 : Int) <= dir)) (PreH42 : (dir < 2)) (PreH43 : ((0 : Int) <= pos)) (PreH44 : (pos < W)) (PreH45 : ((0 : Int) <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH48 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH49 : (dp ≠ (0 : Int))) (PreH50 : (ndp ≠ (0 : Int))) (PreH51 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH52 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH53 : (TurtleLayerMeaning commands i changes current_table)) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH55 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos)) ” &&
  “ ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) < (((changes + 1) * 2) * W)) ” &&
  “ (pos < W) ” &&
  “ (pos >= (0 : Int)) ” &&
  “ ((0 : Int) <= (Z.lxor dir 1)) ” &&
  “ ((Z.lxor dir 1) < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  (((ndp + ((((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ndp (((((c + flip) * 2) + (Z.lxor dir 1)) * W) + pos) (0 : Int) (((changes + 1) * 2) * W) next_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1)))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + (-1)) < W) ” &&
  “ ((pos + (-1)) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + (-1)) >= INT_MIN) ” &&
  “ (dir ≠ (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  (((ndp + ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ndp (((((c + flip) * 2) + dir) * W) + (pos + (-1))) (0 : Int) (((changes + 1) * 2) * W) next_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip ≠ (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + 1) < W) ” &&
  “ ((pos + 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + 1) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + 1) >= INT_MIN) ” &&
  “ (dir = (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip ≠ (0 : Int)) ”
  &&  (((ndp + ((((((c + flip) * 2) + dir) * W) + (pos + 1)) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ndp (((((c + flip) * 2) + dir) * W) + (pos + 1)) (0 : Int) (((changes + 1) * 2) * W) next_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1))))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + (-1)) < W)) (PreH4 : ((pos + (-1)) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1)) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1)) >= INT_MIN)) (PreH27 : (dir ≠ (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + (-1)))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + (-1)) < W) ” &&
  “ ((pos + (-1)) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + (-1)) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + (-1)) >= INT_MIN) ” &&
  “ (dir ≠ (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  (((ndp + ((((((c + flip) * 2) + dir) * W) + (pos + (-1))) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ndp (((((c + flip) * 2) + dir) * W) + (pos + (-1))) (0 : Int) (((changes + 1) * 2) * W) next_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (current_table : (List Int)) (next_table : (List Int)) (len : Int) (W : Int) (O : Int) (i : Int) (c : Int) (dir : Int) (pos : Int) (flip : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1)))) (PreH2 : ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W))) (PreH3 : ((pos + 1) < W)) (PreH4 : ((pos + 1) >= (0 : Int))) (PreH5 : ((0 : Int) <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1) >= INT_MIN)) (PreH27 : (dir = (0 : Int))) (PreH28 : ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84)) (PreH29 : ((c + flip) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Int) (commands)))) (PreH33 : (W = ((2 * len) + 1))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < len)) (PreH42 : ((0 : Int) <= c)) (PreH43 : (c <= changes)) (PreH44 : ((0 : Int) <= dir)) (PreH45 : (dir < 2)) (PreH46 : ((0 : Int) <= pos)) (PreH47 : (pos < W)) (PreH48 : ((0 : Int) <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int))) (PreH51 : ((((changes + 1) * 2) * W) <= INT_MAX)) (PreH52 : (dp ≠ (0 : Int))) (PreH53 : (ndp ≠ (0 : Int))) (PreH54 : (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W))) (PreH55 : (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W))) (PreH56 : (TurtleLayerMeaning commands i changes current_table)) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table)) (PreH58 : (flip = (0 : Int))) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) next_table)
|--
  “ ((0 : Int) <= (((((c + flip) * 2) + dir) * W) + (pos + 1))) ” &&
  “ ((((((c + flip) * 2) + dir) * W) + (pos + 1)) < (((changes + 1) * 2) * W)) ” &&
  “ ((pos + 1) < W) ” &&
  “ ((pos + 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ (flip <= INT_MAX) ” &&
  “ (pos <= INT_MAX) ” &&
  “ (dir <= INT_MAX) ” &&
  “ (c <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (W <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (changes <= INT_MAX) ” &&
  “ ((pos + 1) <= INT_MAX) ” &&
  “ (flip >= INT_MIN) ” &&
  “ (pos >= INT_MIN) ” &&
  “ (dir >= INT_MIN) ” &&
  “ (c >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (W >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (changes >= INT_MIN) ” &&
  “ ((pos + 1) >= INT_MIN) ” &&
  “ (dir = (0 : Int)) ” &&
  “ ((Znth i (commands ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 84) ” &&
  “ ((c + flip) <= changes) ” &&
  “ (flip <= 1) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= dir) ” &&
  “ (dir < 2) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < W) ” &&
  “ ((0 : Int) <= flip) ” &&
  “ (flip <= 2) ” &&
  “ ((Znth ((((c * 2) + dir) * W) + pos) current_table (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((((changes + 1) * 2) * W) <= INT_MAX) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (current_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (next_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands i changes current_table) ” &&
  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2) + dir) * W) + pos)) + flip) next_table) ” &&
  “ (flip = (0 : Int)) ”
  &&  (((ndp + ((((((c + flip) * 2) + dir) * W) + (pos + 1)) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i ndp (((((c + flip) * 2) + dir) * W) + (pos + 1)) (0 : Int) (((changes + 1) * 2) * W) next_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) current_table)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ ((0 : Int) <= ((((c * 2) + d) * W) + p)) ” &&
  “ (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W)) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (p < W) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + p)) ” &&
  “ (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans) ”
  &&  (((dp + (((((c * 2) + d) * W) + p) * sizeof(UCHAR)))) # UChar |-> ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int))))
  ** (ucharArray.missing_i dp ((((c * 2) + d) * W) + p) (0 : Int) (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (c : Int) (d : Int) (p : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH2 : (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Int) (commands)))) (PreH12 : (W = ((2 * len) + 1))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c <= changes)) (PreH21 : ((0 : Int) <= d)) (PreH22 : (d < 2)) (PreH23 : ((0 : Int) <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c) 1) = (0 : Int))) (PreH26 : ((0 : Int) <= ans)) (PreH27 : (ans <= len)) (PreH28 : ((0 : Int) <= ((((c * 2) + d) * W) + p))) (PreH29 : (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W))) (PreH30 : (dp ≠ (0 : Int))) (PreH31 : (ndp ≠ (0 : Int))) (PreH32 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH33 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH34 : (TurtleLayerMeaning commands len changes final_table)) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans)) (PreH36 : ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int))) ,
  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (INT_MIN < (p - O)) ” &&
  “ ((p - O) <= INT_MAX) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + p)) ” &&
  “ (((((c * 2) + d) * W) + p) < (((changes + 1) * 2) * W)) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (O <= INT_MAX) ” &&
  “ (len <= INT_MAX) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (O >= INT_MIN) ” &&
  “ (len >= INT_MIN) ” &&
  “ (p < W) ” &&
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= changes) ” &&
  “ ((0 : Int) <= d) ” &&
  “ (d < 2) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= W) ” &&
  “ ((Z.land (changes - c) 1) = (0 : Int)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ ((0 : Int) <= ((((c * 2) + d) * W) + p)) ” &&
  “ (((((c * 2) + d) * W) + p) <= (((changes + 1) * 2) * W)) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (TurtleLayerMeaning commands len changes final_table) ” &&
  “ (TurtleAnswerPrefix commands changes ((((c * 2) + d) * W) + p) ans) ” &&
  “ ((Znth ((((c * 2) + d) * W) + p) final_table (0 : Int)) ≠ (0 : Int)) ”
  &&  (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH16 : (Spec changes commands ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full dp (((changes + 1) * 2) * W) final_table)
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (Spec changes commands ans) ”
  &&  (ucharArray.full dp (((n + 1) * 2) * ((2 * len) + 1)) final_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (commands : (List Int)) (s : Int) (changes : Int) (final_table : (List Int)) (spare_table : (List Int)) (len : Int) (W : Int) (O : Int) (ans : Int) (dp : Int) (ndp : Int) ,
forall (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Int) (commands)))) (PreH3 : (W = ((2 * len) + 1))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84)))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp ≠ (0 : Int))) (PreH13 : (ndp ≠ (0 : Int))) (PreH14 : (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W))) (PreH15 : (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W))) (PreH16 : (Spec changes commands ans)) ,
  (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full ndp (((changes + 1) * 2) * W) spare_table)
|--
  “ (changes = n) ” &&
  “ (len = ((@Zlength Int) (commands))) ” &&
  “ (W = ((2 * len) + 1)) ” &&
  “ (O = len) ” &&
  “ (1 <= len) ” &&
  “ (len <= 100) ” &&
  “ (1 <= changes) ” &&
  “ (changes <= 50) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < len)) -> (((Znth k commands (0 : Int)) = 70) ∨ ((Znth k commands (0 : Int)) = 84))) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= len) ” &&
  “ (dp ≠ (0 : Int)) ” &&
  “ (ndp ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (final_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (((@Zlength Int) (spare_table)) = (((changes + 1) * 2) * W)) ” &&
  “ (Spec changes commands ans) ”
  &&  (ucharArray.full ndp (((n + 1) * 2) * ((2 * len) + 1)) spare_table)
  ** (charArray.full s (len + 1) (commands ++ ((0 : Int) :: (@List.nil Int))))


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
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
  proof_of_solver_safety_wit_60 : solver_safety_wit_60 (programVariables := programVariables)
  proof_of_solver_safety_wit_61 : solver_safety_wit_61 (programVariables := programVariables)
  proof_of_solver_safety_wit_62 : solver_safety_wit_62 (programVariables := programVariables)
  proof_of_solver_safety_wit_63 : solver_safety_wit_63 (programVariables := programVariables)
  proof_of_solver_safety_wit_64 : solver_safety_wit_64 (programVariables := programVariables)
  proof_of_solver_safety_wit_65 : solver_safety_wit_65 (programVariables := programVariables)
  proof_of_solver_safety_wit_66 : solver_safety_wit_66 (programVariables := programVariables)
  proof_of_solver_safety_wit_67 : solver_safety_wit_67 (programVariables := programVariables)
  proof_of_solver_safety_wit_68 : solver_safety_wit_68 (programVariables := programVariables)
  proof_of_solver_safety_wit_69 : solver_safety_wit_69 (programVariables := programVariables)
  proof_of_solver_safety_wit_70 : solver_safety_wit_70 (programVariables := programVariables)
  proof_of_solver_safety_wit_71 : solver_safety_wit_71 (programVariables := programVariables)
  proof_of_solver_safety_wit_72 : solver_safety_wit_72 (programVariables := programVariables)
  proof_of_solver_safety_wit_73 : solver_safety_wit_73 (programVariables := programVariables)
  proof_of_solver_safety_wit_74 : solver_safety_wit_74 (programVariables := programVariables)
  proof_of_solver_safety_wit_75 : solver_safety_wit_75 (programVariables := programVariables)
  proof_of_solver_safety_wit_76 : solver_safety_wit_76 (programVariables := programVariables)
  proof_of_solver_safety_wit_77 : solver_safety_wit_77 (programVariables := programVariables)
  proof_of_solver_safety_wit_78 : solver_safety_wit_78 (programVariables := programVariables)
  proof_of_solver_safety_wit_79 : solver_safety_wit_79 (programVariables := programVariables)
  proof_of_solver_safety_wit_80 : solver_safety_wit_80 (programVariables := programVariables)
  proof_of_solver_safety_wit_81 : solver_safety_wit_81 (programVariables := programVariables)
  proof_of_solver_safety_wit_82 : solver_safety_wit_82 (programVariables := programVariables)
  proof_of_solver_safety_wit_83 : solver_safety_wit_83 (programVariables := programVariables)
  proof_of_solver_safety_wit_84 : solver_safety_wit_84 (programVariables := programVariables)
  proof_of_solver_safety_wit_85 : solver_safety_wit_85 (programVariables := programVariables)
  proof_of_solver_safety_wit_86 : solver_safety_wit_86 (programVariables := programVariables)
  proof_of_solver_safety_wit_87 : solver_safety_wit_87 (programVariables := programVariables)
  proof_of_solver_safety_wit_88 : solver_safety_wit_88 (programVariables := programVariables)
  proof_of_solver_safety_wit_89 : solver_safety_wit_89 (programVariables := programVariables)
  proof_of_solver_safety_wit_90 : solver_safety_wit_90 (programVariables := programVariables)
  proof_of_solver_safety_wit_91 : solver_safety_wit_91 (programVariables := programVariables)
  proof_of_solver_safety_wit_92 : solver_safety_wit_92 (programVariables := programVariables)
  proof_of_solver_safety_wit_93 : solver_safety_wit_93 (programVariables := programVariables)
  proof_of_solver_safety_wit_94 : solver_safety_wit_94 (programVariables := programVariables)
  proof_of_solver_safety_wit_95 : solver_safety_wit_95 (programVariables := programVariables)
  proof_of_solver_safety_wit_96 : solver_safety_wit_96 (programVariables := programVariables)
  proof_of_solver_safety_wit_97 : solver_safety_wit_97 (programVariables := programVariables)
  proof_of_solver_safety_wit_98 : solver_safety_wit_98 (programVariables := programVariables)
  proof_of_solver_safety_wit_99 : solver_safety_wit_99 (programVariables := programVariables)
  proof_of_solver_safety_wit_100 : solver_safety_wit_100 (programVariables := programVariables)
  proof_of_solver_safety_wit_101 : solver_safety_wit_101 (programVariables := programVariables)
  proof_of_solver_safety_wit_102 : solver_safety_wit_102 (programVariables := programVariables)
  proof_of_solver_safety_wit_103 : solver_safety_wit_103 (programVariables := programVariables)
  proof_of_solver_safety_wit_104 : solver_safety_wit_104 (programVariables := programVariables)
  proof_of_solver_safety_wit_105 : solver_safety_wit_105 (programVariables := programVariables)
  proof_of_solver_safety_wit_106 : solver_safety_wit_106 (programVariables := programVariables)
  proof_of_solver_safety_wit_107 : solver_safety_wit_107 (programVariables := programVariables)
  proof_of_solver_safety_wit_108 : solver_safety_wit_108 (programVariables := programVariables)
  proof_of_solver_safety_wit_109 : solver_safety_wit_109 (programVariables := programVariables)
  proof_of_solver_safety_wit_110 : solver_safety_wit_110 (programVariables := programVariables)
  proof_of_solver_safety_wit_111 : solver_safety_wit_111 (programVariables := programVariables)
  proof_of_solver_safety_wit_112 : solver_safety_wit_112 (programVariables := programVariables)
  proof_of_solver_safety_wit_113 : solver_safety_wit_113 (programVariables := programVariables)
  proof_of_solver_safety_wit_114 : solver_safety_wit_114 (programVariables := programVariables)
  proof_of_solver_safety_wit_115 : solver_safety_wit_115 (programVariables := programVariables)
  proof_of_solver_safety_wit_116 : solver_safety_wit_116 (programVariables := programVariables)
  proof_of_solver_safety_wit_117 : solver_safety_wit_117 (programVariables := programVariables)
  proof_of_solver_safety_wit_118 : solver_safety_wit_118 (programVariables := programVariables)
  proof_of_solver_safety_wit_119 : solver_safety_wit_119 (programVariables := programVariables)
  proof_of_solver_safety_wit_120 : solver_safety_wit_120 (programVariables := programVariables)
  proof_of_solver_safety_wit_121 : solver_safety_wit_121 (programVariables := programVariables)
  proof_of_solver_safety_wit_122 : solver_safety_wit_122 (programVariables := programVariables)
  proof_of_solver_safety_wit_123 : solver_safety_wit_123 (programVariables := programVariables)
  proof_of_solver_safety_wit_124 : solver_safety_wit_124 (programVariables := programVariables)
  proof_of_solver_safety_wit_125 : solver_safety_wit_125 (programVariables := programVariables)
  proof_of_solver_safety_wit_126 : solver_safety_wit_126 (programVariables := programVariables)
  proof_of_solver_safety_wit_127 : solver_safety_wit_127 (programVariables := programVariables)
  proof_of_solver_safety_wit_128 : solver_safety_wit_128 (programVariables := programVariables)
  proof_of_solver_safety_wit_129 : solver_safety_wit_129 (programVariables := programVariables)
  proof_of_solver_safety_wit_130 : solver_safety_wit_130 (programVariables := programVariables)
  proof_of_solver_safety_wit_131 : solver_safety_wit_131 (programVariables := programVariables)
  proof_of_solver_safety_wit_132 : solver_safety_wit_132 (programVariables := programVariables)
  proof_of_solver_safety_wit_133 : solver_safety_wit_133 (programVariables := programVariables)
  proof_of_solver_safety_wit_134 : solver_safety_wit_134 (programVariables := programVariables)
  proof_of_solver_safety_wit_135 : solver_safety_wit_135 (programVariables := programVariables)
  proof_of_solver_safety_wit_136 : solver_safety_wit_136 (programVariables := programVariables)
  proof_of_solver_safety_wit_137 : solver_safety_wit_137 (programVariables := programVariables)
  proof_of_solver_safety_wit_138 : solver_safety_wit_138 (programVariables := programVariables)
  proof_of_solver_safety_wit_139 : solver_safety_wit_139 (programVariables := programVariables)
  proof_of_solver_safety_wit_140 : solver_safety_wit_140 (programVariables := programVariables)
  proof_of_solver_safety_wit_141 : solver_safety_wit_141 (programVariables := programVariables)
  proof_of_solver_safety_wit_142 : solver_safety_wit_142 (programVariables := programVariables)
  proof_of_solver_safety_wit_143 : solver_safety_wit_143 (programVariables := programVariables)
  proof_of_solver_safety_wit_144 : solver_safety_wit_144 (programVariables := programVariables)
  proof_of_solver_safety_wit_145 : solver_safety_wit_145 (programVariables := programVariables)
  proof_of_solver_safety_wit_146 : solver_safety_wit_146 (programVariables := programVariables)
  proof_of_solver_safety_wit_147 : solver_safety_wit_147 (programVariables := programVariables)
  proof_of_solver_safety_wit_148 : solver_safety_wit_148 (programVariables := programVariables)
  proof_of_solver_safety_wit_149 : solver_safety_wit_149 (programVariables := programVariables)
  proof_of_solver_safety_wit_150 : solver_safety_wit_150 (programVariables := programVariables)
  proof_of_solver_safety_wit_151 : solver_safety_wit_151 (programVariables := programVariables)
  proof_of_solver_safety_wit_152 : solver_safety_wit_152 (programVariables := programVariables)
  proof_of_solver_safety_wit_153 : solver_safety_wit_153 (programVariables := programVariables)
  proof_of_solver_safety_wit_154 : solver_safety_wit_154 (programVariables := programVariables)
  proof_of_solver_safety_wit_155 : solver_safety_wit_155 (programVariables := programVariables)
  proof_of_solver_safety_wit_156 : solver_safety_wit_156 (programVariables := programVariables)
  proof_of_solver_safety_wit_157 : solver_safety_wit_157 (programVariables := programVariables)
  proof_of_solver_safety_wit_158 : solver_safety_wit_158 (programVariables := programVariables)
  proof_of_solver_safety_wit_159 : solver_safety_wit_159 (programVariables := programVariables)
  proof_of_solver_safety_wit_160 : solver_safety_wit_160 (programVariables := programVariables)
  proof_of_solver_safety_wit_161 : solver_safety_wit_161 (programVariables := programVariables)
  proof_of_solver_safety_wit_162 : solver_safety_wit_162 (programVariables := programVariables)
  proof_of_solver_safety_wit_163 : solver_safety_wit_163 (programVariables := programVariables)
  proof_of_solver_safety_wit_164 : solver_safety_wit_164 (programVariables := programVariables)
  proof_of_solver_safety_wit_165 : solver_safety_wit_165 (programVariables := programVariables)
  proof_of_solver_safety_wit_166 : solver_safety_wit_166 (programVariables := programVariables)
  proof_of_solver_safety_wit_167 : solver_safety_wit_167 (programVariables := programVariables)
  proof_of_solver_safety_wit_168 : solver_safety_wit_168 (programVariables := programVariables)
  proof_of_solver_safety_wit_169 : solver_safety_wit_169 (programVariables := programVariables)
  proof_of_solver_safety_wit_170 : solver_safety_wit_170 (programVariables := programVariables)
  proof_of_solver_safety_wit_171 : solver_safety_wit_171 (programVariables := programVariables)
  proof_of_solver_safety_wit_172 : solver_safety_wit_172 (programVariables := programVariables)
  proof_of_solver_safety_wit_173 : solver_safety_wit_173 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_4 : solver_entail_wit_7_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_5 : solver_entail_wit_7_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_6 : solver_entail_wit_7_6 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_3 : solver_entail_wit_8_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_4 : solver_entail_wit_8_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_5 : solver_entail_wit_8_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_6 : solver_entail_wit_8_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_4 : solver_entail_wit_9_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_5 : solver_entail_wit_9_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_6 : solver_entail_wit_9_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_7 : solver_entail_wit_9_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_8 : solver_entail_wit_9_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_9 : solver_entail_wit_9_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_10 : solver_entail_wit_9_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_11 : solver_entail_wit_9_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14 : solver_entail_wit_14 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_16 : solver_entail_wit_16 (programVariables := programVariables)
  proof_of_solver_entail_wit_17 : solver_entail_wit_17 (programVariables := programVariables)
  proof_of_solver_entail_wit_18 : solver_entail_wit_18 (programVariables := programVariables)
  proof_of_solver_entail_wit_19 : solver_entail_wit_19 (programVariables := programVariables)
  proof_of_solver_entail_wit_20_1 : solver_entail_wit_20_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_20_2 : solver_entail_wit_20_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_20_3 : solver_entail_wit_20_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_20_4 : solver_entail_wit_20_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_20_5 : solver_entail_wit_20_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_21 : solver_entail_wit_21 (programVariables := programVariables)
  proof_of_solver_entail_wit_22_1 : solver_entail_wit_22_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_22_2 : solver_entail_wit_22_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_23 : solver_entail_wit_23 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_goal
