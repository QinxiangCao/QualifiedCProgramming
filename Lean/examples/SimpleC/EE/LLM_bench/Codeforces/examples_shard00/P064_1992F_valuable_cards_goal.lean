import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P064_1992F_valuable_cards_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) ,
forall (PreH1 : (2 <= x)) (PreH2 : (x <= 100000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH6 : (Pre x values)) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "used" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) ,
forall (PreH1 : (2 <= x)) (PreH2 : (x <= 100000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH6 : (Pre x values)) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "used" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "products_buf" ) )) # Ptr |->_)
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ ((x + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "products_buf" ) )) # Ptr |->_)
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "segments" ) )) # Int |->_)
  ** ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.undef_full retval_2 (x + 1))
  ** ((( &( "products_buf" ) )) # Ptr |-> (retval_2))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "count" ) )) # Int |->_)
  ** (intArray.undef_full retval_2 (x + 1))
  ** ((( &( "products_buf" ) )) # Ptr |-> (retval_2))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "segments" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.undef_full retval_2 (x + 1))
  ** ((( &( "products_buf" ) )) # Ptr |-> (retval_2))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "segments" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.undef_full retval_2 (x + 1))
  ** ((( &( "products_buf" ) )) # Ptr |-> (retval_2))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** ((( &( "segments" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** ((( &( "products_buf" ) )) # Ptr |-> (retval_2))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** ((( &( "segments" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** ((( &( "products_buf" ) )) # Ptr |-> (retval_2))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (ucharArray.full retval (x + 1) ((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1))))))
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** ((( &( "segments" ) )) # Int |-> (1))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** ((( &( "products_buf" ) )) # Ptr |-> (retval_2))
  ** ((( &( "used" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((x ≠ (INT_MIN)) ∨ ((Znth i values (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth i values (0 : Int)) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) = (0 : Int))) ,
  ((( &( "reaches" ) )) # Int |->_)
  ** ((( &( "old" ) )) # Int |-> (count))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) = (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "reaches" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "old" ) )) # Int |-> (count))
  ** (intArray.full a n values)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products_before_append)))) (PreH25 : (reaches = (0 : Int))) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH32 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((x ≠ (INT_MIN)) ∨ (v ≠ (-1))) ” &&
  “ (v ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products_before_append)))) (PreH25 : (reaches = 1)) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH32 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((x ≠ (INT_MIN)) ∨ (v ≠ (-1))) ” &&
  “ (v ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((x ≠ (INT_MIN)) ∨ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ (-1))) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((x ≠ (INT_MIN)) ∨ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ (-1))) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ”

noncomputable def solver_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

noncomputable def solver_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ”

noncomputable def solver_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = 1)) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = (0 : Int))) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = 1)) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = 1)) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = (0 : Int))) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = (0 : Int))) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (1))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ False ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ False ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((segments + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (segments + 1)) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> ((segments + 1)))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (ucharArray.full used (x + 1) ((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap)))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (ucharArray.full used (x + 1) ((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap)))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (1))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** (intArray.full a n values)
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (ucharArray.full retval (x + 1) ((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1))))))
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** (intArray.full a n values)
|--
  EX products : (List Int), EX bitmap : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ (1 = ((@Zlength Int) (products))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (0 : Int) 1 products) ” &&
  “ (ValuableForcedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableAlignedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableBitmap x products bitmap) ”
  &&  (intArray.full a n values)
  ** (intArray.seg retval_2 (0 : Int) 1 products)
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** (ucharArray.full retval (x + 1) bitmap)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : (n = ((@Zlength Int) (values)))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  EX products : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ (1 = ((@Zlength Int) (products))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1))))))) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (0 : Int) 1 products) ” &&
  “ (ValuableForcedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableAlignedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableBitmap x products ((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1)))))) ”
  &&  (intArray.seg retval_2 (0 : Int) 1 products)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) = (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment : (List Int), EX base_products : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (1 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= x) ” &&
  “ ((Z.rem x (Znth i values (0 : Int))) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (count = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (count) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment (Znth i values (0 : Int)) base_products (0 : Int) products_2 (0 : Int)) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) = (0 : Int))) ,
  TT && emp 
|--
  EX segment : (List Int),
  “ (1 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= x) ” &&
  “ (((@Zlength Int) (products)) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))))) ” &&
  “ (((@Zlength Int) (products)) <= ((@Zlength Int) (products))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (products))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))) ” &&
  “ (ValuableClosureState x segment (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products)) (0 : Int) products (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  (“ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap))
  ||
  (EX segment_2 : (List Int), EX base_products_2 : (List Int), EX bitmap_2 : (List Int), EX i_2 : Int, EX v_2 : Int, EX segments_2 : Int, EX old_2 : Int, EX count_2 : Int, EX j_2 : Int, EX reaches_2 : Int, EX products_buf_2 : Int, EX used_2 : Int,
  “ (1 <= ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) ” &&
  “ (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2) <= x) ” &&
  “ (reaches_2 <= INT_MAX) ” &&
  “ (j_2 <= INT_MAX) ” &&
  “ (count_2 <= INT_MAX) ” &&
  “ (old_2 <= INT_MAX) ” &&
  “ (segments_2 <= INT_MAX) ” &&
  “ (v_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches_2 >= INT_MIN) ” &&
  “ (j_2 >= INT_MIN) ” &&
  “ (count_2 >= INT_MIN) ” &&
  “ (old_2 >= INT_MIN) ” &&
  “ (segments_2 >= INT_MIN) ” &&
  “ (v_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) = (0 : Int)) ” &&
  “ ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v_2)) ” &&
  “ (j_2 < old_2) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (v_2 = (Znth i_2 values (0 : Int))) ” &&
  “ (1 <= v_2) ” &&
  “ (v_2 <= x) ” &&
  “ ((Z.rem x v_2) = (0 : Int)) ” &&
  “ (1 <= segments_2) ” &&
  “ (segments_2 <= (i_2 + 1)) ” &&
  “ (old_2 = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old_2) (products_before_append))) ” &&
  “ (1 <= old_2) ” &&
  “ (old_2 <= count_2) ” &&
  “ (count_2 <= x) ” &&
  “ ((0 : Int) <= j_2) ” &&
  “ (j_2 <= old_2) ” &&
  “ (count_2 = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches_2 = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count_2)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableForcedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableAlignedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v_2 base_products_2 j_2 products_before_append reaches_2) ” &&
  “ (ValuableBitmap x products_before_append bitmap_2) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf_2 (0 : Int) count_2 products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "v" ) )) # Int |-> (v_2))
  ** ((( &( "segments" ) )) # Int |-> (segments_2))
  ** ((( &( "old" ) )) # Int |-> (old_2))
  ** ((( &( "count" ) )) # Int |-> (count_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "reaches" ) )) # Int |-> (reaches_2))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf_2))
  ** (intArray.undef_seg products_buf_2 count_2 (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used_2))
  ** (ucharArray.full used_2 (x + 1) bitmap_2))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  (EX segment_2 : (List Int), EX base_products_2 : (List Int), EX bitmap_2 : (List Int), EX i_2 : Int, EX v_2 : Int, EX segments_2 : Int, EX old_2 : Int, EX count_2 : Int, EX j_2 : Int, EX reaches_2 : Int, EX products_buf_2 : Int, EX used_2 : Int,
  “ (1 <= ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) ” &&
  “ (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2) <= x) ” &&
  “ (reaches_2 <= INT_MAX) ” &&
  “ (j_2 <= INT_MAX) ” &&
  “ (count_2 <= INT_MAX) ” &&
  “ (old_2 <= INT_MAX) ” &&
  “ (segments_2 <= INT_MAX) ” &&
  “ (v_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches_2 >= INT_MIN) ” &&
  “ (j_2 >= INT_MIN) ” &&
  “ (count_2 >= INT_MIN) ” &&
  “ (old_2 >= INT_MIN) ” &&
  “ (segments_2 >= INT_MIN) ” &&
  “ (v_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) = (0 : Int)) ” &&
  “ ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v_2)) ” &&
  “ (j_2 < old_2) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (v_2 = (Znth i_2 values (0 : Int))) ” &&
  “ (1 <= v_2) ” &&
  “ (v_2 <= x) ” &&
  “ ((Z.rem x v_2) = (0 : Int)) ” &&
  “ (1 <= segments_2) ” &&
  “ (segments_2 <= (i_2 + 1)) ” &&
  “ (old_2 = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old_2) (products_before_append))) ” &&
  “ (1 <= old_2) ” &&
  “ (old_2 <= count_2) ” &&
  “ (count_2 <= x) ” &&
  “ ((0 : Int) <= j_2) ” &&
  “ (j_2 <= old_2) ” &&
  “ (count_2 = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches_2 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count_2)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableForcedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableAlignedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v_2 base_products_2 j_2 products_before_append reaches_2) ” &&
  “ (ValuableBitmap x products_before_append bitmap_2) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf_2 (0 : Int) count_2 products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "v" ) )) # Int |-> (v_2))
  ** ((( &( "segments" ) )) # Int |-> (segments_2))
  ** ((( &( "old" ) )) # Int |-> (old_2))
  ** ((( &( "count" ) )) # Int |-> (count_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "reaches" ) )) # Int |-> (reaches_2))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf_2))
  ** (intArray.undef_seg products_buf_2 count_2 (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used_2))
  ** (ucharArray.full used_2 (x + 1) bitmap_2))
  ||
  (“ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = 1)) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  “ ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = (0 : Int))) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  “ ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = 1)) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 reaches) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = 1)) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = (0 : Int))) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 reaches) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = (0 : Int))) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) (count + 1) products)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) 1) ” &&
  “ (ValuableBitmap ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) (count + 1) products)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) 1) ” &&
  “ (ValuableBitmap ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) (count + 1) products)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) 1) ” &&
  “ (ValuableBitmap x (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) (count + 1) products)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) ” &&
  “ (ValuableBitmap x (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products reaches) ” &&
  “ (ValuableBitmap x products bitmap) ” &&
  “ (reaches = (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products reaches) ” &&
  “ (ValuableBitmap x products bitmap) ” &&
  “ (reaches = (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products reaches) ” &&
  “ (ValuableBitmap x products bitmap) ” &&
  “ (reaches ≠ (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products reaches) ” &&
  “ (ValuableBitmap x products bitmap) ” &&
  “ (reaches ≠ (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= (segments + 1)) ” &&
  “ ((segments + 1) <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i ((segments + 1) - 1) base_products_2) ” &&
  “ (ValuableForcedHistory x values i ((segments + 1) - 1) base_products_2) ” &&
  “ (ValuableAlignedHistory x values i ((segments + 1) - 1) base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 1) ” &&
  “ (ValuableClearingState x products_2 (0 : Int) bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (2 <= (segments + 1)) ” &&
  “ ((segments + 1) <= (i + 2)) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ (1 <= ((@Zlength Int) (products))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (products))) ” &&
  “ (ValuableOuterState x values i ((segments + 1) - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i ((segments + 1) - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i ((segments + 1) - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products 1) ” &&
  “ (ValuableClearingState x products (0 : Int) bitmap) ”
  &&  emp
)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (ucharArray.full used (x + 1) ((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap)))
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products_2) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 1) ” &&
  “ (ValuableClearingState x products_2 (j + 1) bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (products))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap)))) = (x + 1)) ” &&
  “ (ValuableOuterState x values i (segments - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products 1) ” &&
  “ (ValuableClearingState x products (j + 1) ((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (ucharArray.full used (x + 1) ((@replace_Znth Int) (1) (1) (bitmap)))
  ** (intArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX old_products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (1 = 1) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products_2) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) 1 (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf 1 (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX old_products : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (old_products))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (ValuableClosureState x segment_2 v ((@sublist Int) ((0 : Int)) (old) (old_products)) old old_products 1) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (1) (1) (bitmap)))) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) ((@replace_Znth Int) (1) (1) (bitmap))) ”
  &&  (intArray.seg products_buf (0 : Int) 1 (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf 1 (x + 1))
)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (2 <= segments)) (PreH15 : (segments <= (i + 2))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH18 : (count = 1)) (PreH19 : (1 <= count)) (PreH20 : (count <= x)) (PreH21 : (reaches = 1)) (PreH22 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH23 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH24 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH25 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= v) ” &&
  “ (v < (x + 1)) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (count = 1) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap) ”
  &&  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (intArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) ((1 :: (@List.nil Int)) ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  “ ((Znth v bitmap (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < (x + 1)) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (count = 1) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap) ”
  &&  (intArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  TT && emp 
|--
  “ (((1 :: (@List.nil Int)) ++ (v :: (@List.nil Int))) = (1 :: (v :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (((1 :: (@List.nil Int)) ++ (v :: (@List.nil Int))) = (1 :: (v :: (@List.nil Int))))

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (intArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (intArray.full a n values)
|--
  EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (1 <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) (count + 1) products)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  TT && emp 
|--
  “ (ValuableBitmap x (1 :: (v :: (@List.nil Int))) ((@replace_Znth Int) (v) (1) (bitmap))) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments (1 :: (v :: (@List.nil Int)))) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments (1 :: (v :: (@List.nil Int)))) ” &&
  “ (ValuableOuterState x values (i + 1) segments (1 :: (v :: (@List.nil Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k (1 :: (v :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (1 :: (v :: (@List.nil Int))) (0 : Int)) <= x))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) (1) (bitmap)))) = (x + 1)) ” &&
  “ ((1 + 1) = ((@Zlength Int) ((1 :: (v :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ValuableBitmap x (1 :: (v :: (@List.nil Int))) ((@replace_Znth Int) (v) (1) (bitmap)))

noncomputable def solver_entail_wit_14_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ValuableAlignedHistory x values (i + 1) segments (1 :: (v :: (@List.nil Int))))

noncomputable def solver_entail_wit_14_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ValuableForcedHistory x values (i + 1) segments (1 :: (v :: (@List.nil Int))))

noncomputable def solver_entail_wit_14_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ValuableOuterState x values (i + 1) segments (1 :: (v :: (@List.nil Int))))

noncomputable def solver_entail_wit_14_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k (1 :: (v :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (1 :: (v :: (@List.nil Int))) (0 : Int)) <= x)))

noncomputable def solver_entail_wit_14_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (((@Zlength Int) (((@replace_Znth Int) (v) (1) (bitmap)))) = (x + 1))

noncomputable def solver_entail_wit_14_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  ((1 + 1) = ((@Zlength Int) ((1 :: (v :: (@List.nil Int))))))

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values (i + 1) segments (1 :: (@List.nil Int))) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments (1 :: (@List.nil Int))) ” &&
  “ (ValuableOuterState x values (i + 1) segments (1 :: (@List.nil Int))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (1 :: (@List.nil Int)) (0 : Int))) ∧ ((Znth k (1 :: (@List.nil Int)) (0 : Int)) <= x))) ” &&
  “ (1 = ((@Zlength Int) ((1 :: (@List.nil Int))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ValuableAlignedHistory x values (i + 1) segments (1 :: (@List.nil Int)))

noncomputable def solver_entail_wit_14_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ValuableForcedHistory x values (i + 1) segments (1 :: (@List.nil Int)))

noncomputable def solver_entail_wit_14_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ValuableOuterState x values (i + 1) segments (1 :: (@List.nil Int)))

noncomputable def solver_entail_wit_14_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (1 :: (@List.nil Int)) (0 : Int))) ∧ ((Znth k (1 :: (@List.nil Int)) (0 : Int)) <= x)))

noncomputable def solver_entail_wit_14_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (1 = ((@Zlength Int) ((1 :: (@List.nil Int)))))

noncomputable def solver_entail_wit_14_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products_2) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  (ValuableAlignedHistory x values (i + 1) segments products)

noncomputable def solver_entail_wit_14_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  (ValuableForcedHistory x values (i + 1) segments products)

noncomputable def solver_entail_wit_14_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  (ValuableOuterState x values (i + 1) segments products)

noncomputable def solver_entail_wit_14_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products_2) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  (ValuableAlignedHistory x values (i + 1) segments products)

noncomputable def solver_entail_wit_14_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  (ValuableForcedHistory x values (i + 1) segments products)

noncomputable def solver_entail_wit_14_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  (ValuableOuterState x values (i + 1) segments products)

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) ” &&
  “ (ValuableAlignedHistory x values n segments products_2) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ”
  &&  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_2)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values n segments products) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  (ValuableAlignedHistory x values n segments products)

noncomputable def solver_entail_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (segments : Int) (count : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments)) (PreH3 : (ValuableAlignedHistory x values n segments products)) (PreH4 : (count = ((@Zlength Int) (products)))) (PreH5 : (1 <= count)) (PreH6 : (count <= x)) (PreH7 : (((@Zlength Int) (bitmap)) = (x + 1))) ,
  (intArray.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) ”
  &&  (intArray.full a n values)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) ,
forall (PreH1 : (2 <= x)) (PreH2 : (x <= 100000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH6 : (Pre x values)) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n values)
|--
  “ ((0 : Int) <= (x + 1)) ” &&
  “ ((x + 1) <= INT_MAX) ” &&
  “ ((x + 1) = (x + 1)) ” &&
  “ (1 = 1) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (intArray.full a n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= (x + 1)) ” &&
  “ (((x + 1) * sizeof(INT)) = ((x + 1) * sizeof(INT))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (intArray.undef_full retval_2 (x + 1))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** (intArray.full a n values)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** (ucharArray.full retval (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** (intArray.full a n values)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (((retval + (1 * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i retval 1 (0 : Int) (x + 1) ((@repeat_Z Int) ((0 : Int)) ((x + 1))))
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg retval_2 1 (x + 1))
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments products) ” &&
  “ (ValuableForcedHistory x values i segments products) ” &&
  “ (ValuableAlignedHistory x values i segments products) ” &&
  “ (ValuableBitmap x products bitmap) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products_before_append)))) (PreH25 : (reaches = 1)) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH32 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) products_before_append (0 : Int))))
  ** (intArray.missing_i products_buf j (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products_before_append)))) (PreH25 : (reaches = (0 : Int))) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH32 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) products_before_append (0 : Int))))
  ** (intArray.missing_i products_buf j (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) products_before_append (0 : Int))))
  ** (intArray.missing_i products_buf j (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) products_before_append (0 : Int))))
  ** (intArray.missing_i products_buf j (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) products_before_append (0 : Int))))
  ** (intArray.missing_i products_buf j (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) products_before_append (0 : Int))))
  ** (intArray.missing_i products_buf j (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH2 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH3 : (reaches <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (reaches >= INT_MIN)) (PreH12 : (j >= INT_MIN)) (PreH13 : (count >= INT_MIN)) (PreH14 : (old >= INT_MIN)) (PreH15 : (segments >= INT_MIN)) (PreH16 : (v >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH20 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH21 : (j < old)) (PreH22 : (n = ((@Zlength Int) (values)))) (PreH23 : (2 <= x)) (PreH24 : (x <= 100000)) (PreH25 : (1 <= ((@Zlength Int) (values)))) (PreH26 : (((@Zlength Int) (values)) <= 100000)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH28 : (Pre x values)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < n)) (PreH31 : (v = (Znth i values (0 : Int)))) (PreH32 : (1 <= v)) (PreH33 : (v <= x)) (PreH34 : ((Z.rem x v) = (0 : Int))) (PreH35 : (1 <= segments)) (PreH36 : (segments <= (i + 1))) (PreH37 : (old = ((@Zlength Int) (base_products)))) (PreH38 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH39 : (1 <= old)) (PreH40 : (old <= count)) (PreH41 : (count <= x)) (PreH42 : ((0 : Int) <= j)) (PreH43 : (j <= old)) (PreH44 : (count = ((@Zlength Int) (products_before_append)))) (PreH45 : (reaches = 1)) (PreH46 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH47 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH48 : (ValuableOuterState x values i segments base_products)) (PreH49 : (ValuableForcedHistory x values i segments base_products)) (PreH50 : (ValuableAlignedHistory x values i segments base_products)) (PreH51 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH52 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((used + (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) * sizeof(UCHAR)))) # UChar |-> ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int))))
  ** (ucharArray.missing_i used ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) (0 : Int) (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH2 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH3 : (reaches <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (reaches >= INT_MIN)) (PreH12 : (j >= INT_MIN)) (PreH13 : (count >= INT_MIN)) (PreH14 : (old >= INT_MIN)) (PreH15 : (segments >= INT_MIN)) (PreH16 : (v >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH20 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH21 : (j < old)) (PreH22 : (n = ((@Zlength Int) (values)))) (PreH23 : (2 <= x)) (PreH24 : (x <= 100000)) (PreH25 : (1 <= ((@Zlength Int) (values)))) (PreH26 : (((@Zlength Int) (values)) <= 100000)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH28 : (Pre x values)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < n)) (PreH31 : (v = (Znth i values (0 : Int)))) (PreH32 : (1 <= v)) (PreH33 : (v <= x)) (PreH34 : ((Z.rem x v) = (0 : Int))) (PreH35 : (1 <= segments)) (PreH36 : (segments <= (i + 1))) (PreH37 : (old = ((@Zlength Int) (base_products)))) (PreH38 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH39 : (1 <= old)) (PreH40 : (old <= count)) (PreH41 : (count <= x)) (PreH42 : ((0 : Int) <= j)) (PreH43 : (j <= old)) (PreH44 : (count = ((@Zlength Int) (products_before_append)))) (PreH45 : (reaches = (0 : Int))) (PreH46 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH47 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH48 : (ValuableOuterState x values i segments base_products)) (PreH49 : (ValuableForcedHistory x values i segments base_products)) (PreH50 : (ValuableAlignedHistory x values i segments base_products)) (PreH51 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH52 : (ValuableBitmap x products_before_append bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((used + (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) * sizeof(UCHAR)))) # UChar |-> ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int))))
  ** (ucharArray.missing_i used ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) (0 : Int) (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = 1)) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  “ ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((used + (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i used ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) (0 : Int) (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = (0 : Int))) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  “ ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((used + (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i used ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) (0 : Int) (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = 1)) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  “ ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH2 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH3 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (j <= INT_MAX)) (PreH6 : (count <= INT_MAX)) (PreH7 : (old <= INT_MAX)) (PreH8 : (segments <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (reaches >= INT_MIN)) (PreH13 : (j >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (old >= INT_MIN)) (PreH16 : (segments >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH21 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH22 : (j < old)) (PreH23 : (n = ((@Zlength Int) (values)))) (PreH24 : (2 <= x)) (PreH25 : (x <= 100000)) (PreH26 : (1 <= ((@Zlength Int) (values)))) (PreH27 : (((@Zlength Int) (values)) <= 100000)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH29 : (Pre x values)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : (v = (Znth i values (0 : Int)))) (PreH33 : (1 <= v)) (PreH34 : (v <= x)) (PreH35 : ((Z.rem x v) = (0 : Int))) (PreH36 : (1 <= segments)) (PreH37 : (segments <= (i + 1))) (PreH38 : (old = ((@Zlength Int) (base_products)))) (PreH39 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH40 : (1 <= old)) (PreH41 : (old <= count)) (PreH42 : (count <= x)) (PreH43 : ((0 : Int) <= j)) (PreH44 : (j <= old)) (PreH45 : (count = ((@Zlength Int) (products_before_append)))) (PreH46 : (reaches = (0 : Int))) (PreH47 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH48 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH49 : (ValuableOuterState x values i segments base_products)) (PreH50 : (ValuableForcedHistory x values i segments base_products)) (PreH51 : (ValuableAlignedHistory x values i segments base_products)) (PreH52 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH53 : (ValuableBitmap x products_before_append bitmap)) ,
  (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  “ ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int)) ” &&
  “ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  (((products_buf + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (intArray.seg products_buf (0 : Int) count products_before_append)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (j < count) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products 1) ” &&
  “ (ValuableClearingState x products j bitmap) ”
  &&  (((products_buf + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) products (0 : Int))))
  ** (intArray.missing_i products_buf j (0 : Int) count products)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (j < count) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products 1) ” &&
  “ (ValuableClearingState x products j bitmap) ”
  &&  (((used + ((Znth (j - (0 : Int)) products (0 : Int)) * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i used (Znth (j - (0 : Int)) products (0 : Int)) (0 : Int) (x + 1) bitmap)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (j >= count) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products 1) ” &&
  “ (ValuableClearingState x products j bitmap) ”
  &&  (((products_buf + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i products_buf (0 : Int) (0 : Int) count products)
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (intArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ (j >= count) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old products 1) ” &&
  “ (ValuableClearingState x products j bitmap) ”
  &&  (((used + (1 * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i used 1 (0 : Int) (x + 1) bitmap)
  ** (intArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** (intArray.full a n values)
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v < (x + 1))) (PreH3 : (reaches <= INT_MAX)) (PreH4 : (count <= INT_MAX)) (PreH5 : (old <= INT_MAX)) (PreH6 : (segments <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (reaches >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (old >= INT_MIN)) (PreH12 : (segments >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (2 <= x)) (PreH17 : (x <= 100000)) (PreH18 : (1 <= ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (values)) <= 100000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH21 : (Pre x values)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : (v = (Znth i values (0 : Int)))) (PreH25 : (1 <= v)) (PreH26 : (v <= x)) (PreH27 : ((Z.rem x v) = (0 : Int))) (PreH28 : (2 <= segments)) (PreH29 : (segments <= (i + 2))) (PreH30 : (old = ((@Zlength Int) (base_products)))) (PreH31 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH32 : (count = 1)) (PreH33 : (1 <= count)) (PreH34 : (count <= x)) (PreH35 : (reaches = 1)) (PreH36 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH37 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH38 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH40 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH41 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= v) ” &&
  “ (v < (x + 1)) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (count = 1) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap) ”
  &&  (((used + (v * sizeof(UCHAR)))) # UChar |-> ((Znth v bitmap (0 : Int))))
  ** (ucharArray.missing_i used v (0 : Int) (x + 1) bitmap)
  ** (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  “ ((Znth v bitmap (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < (x + 1)) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (count = 1) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap) ”
  &&  (((used + (v * sizeof(UCHAR)))) # UChar |->_)
  ** (ucharArray.missing_i used v (0 : Int) (x + 1) bitmap)
  ** (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  “ ((Znth v bitmap (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < (x + 1)) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (count = 1) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap) ”
  &&  (((products_buf + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg products_buf (count + 1) (x + 1))
  ** (ucharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments)) (PreH3 : (ValuableAlignedHistory x values n segments products)) (PreH4 : (count = ((@Zlength Int) (products)))) (PreH5 : (1 <= count)) (PreH6 : (count <= x)) (PreH7 : (((@Zlength Int) (bitmap)) = (x + 1))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (ucharArray.full used (x + 1) bitmap)
|--
  “ ((0 : Int) <= (x + 1)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) ” &&
  “ (ValuableAlignedHistory x values n segments products) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ”
  &&  (ucharArray.full used (x + 1) bitmap)
  ** (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (segments : Int) (count : Int) (products_buf : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments)) (PreH3 : (ValuableAlignedHistory x values n segments products)) (PreH4 : (count = ((@Zlength Int) (products)))) (PreH5 : (1 <= count)) (PreH6 : (count <= x)) (PreH7 : (((@Zlength Int) (bitmap)) = (x + 1))) ,
  (intArray.full a n values)
  ** (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
|--
  “ ((0 : Int) <= count) ” &&
  “ (count <= (x + 1)) ” &&
  “ (((@Zlength Int) (products)) = count) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) ” &&
  “ (ValuableAlignedHistory x values n segments products) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ”
  &&  (intArray.seg products_buf (0 : Int) count products)
  ** (intArray.undef_seg products_buf count (x + 1))
  ** (intArray.full a n values)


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
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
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
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_3 : solver_entail_wit_6_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_4 : solver_entail_wit_6_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_5 : solver_entail_wit_6_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_6 : solver_entail_wit_6_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_7 : solver_entail_wit_6_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_8 : solver_entail_wit_6_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_9 : solver_entail_wit_6_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_10 : solver_entail_wit_6_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_11 : solver_entail_wit_6_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_12 : solver_entail_wit_6_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal
