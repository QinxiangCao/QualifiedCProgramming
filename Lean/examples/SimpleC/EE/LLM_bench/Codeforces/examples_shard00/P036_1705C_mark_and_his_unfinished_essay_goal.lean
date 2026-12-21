import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P036_1705C_mark_and_his_unfinished_essay_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (text)))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** ((( &( "length" ) )) # Int64 |-> (retval))
  ** (int64Array.undef_full ( &( "before" ) ) 40)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ”
)

noncomputable def solver_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((-9223372036854775808) <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) ”
)

noncomputable def solver_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((-9223372036854775808) <= (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int)))) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((-9223372036854775808) <= ((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int)))) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  ((( &( "z" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) i before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) i 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full queries q queries_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "k" ) )) # Int64 |-> ((Znth z queries_data (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((c - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c - 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full queries q queries_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "k" ) )) # Int64 |-> ((Znth z queries_data (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : ((-1) <= i)) (PreH21 : (i < c)) (PreH22 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH23 : (1 <= k)) (PreH24 : (k <= (200000 * (Z.pow (2) (40))))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((-9223372036854775808) <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int)))) ”
)

noncomputable def solver_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((-9223372036854775808) <= (((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int)))) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.full l c lefts)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((Znth i lefts (0 : Int)) + k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i lefts (0 : Int)) + k)) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.full l c lefts)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((Znth i lefts (0 : Int)) + k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i lefts (0 : Int)) + k)) ”
)

noncomputable def solver_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.full l c lefts)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((Znth i lefts (0 : Int)) + k) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.full l c lefts)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((-9223372036854775808) <= ((Znth i lefts (0 : Int)) + k)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k <= (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k <= (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((k - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (k - 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  (charArray.seg answers (0 : Int) (z + 1) (out ++ ((Znth (k - 1) ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg answers (z + 1) q)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((z + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  (charArray.seg answers (0 : Int) (z + 1) (out ++ ((Znth (k - 1) ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg answers (z + 1) q)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (text)))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.undef_full ( &( "before" ) ) 40)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  EX states : (List (List Int)), EX before_data : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (retval = ((@Zlength Int) ((Znth (0 : Int) states __default_2)))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states (0 : Int) before_data) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (0 : Int) before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) (0 : Int) 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (text)))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  TT && emp 
|--
  EX states : (List (List Int)),
  “ (CopyPasteStates text ops states) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) ((Znth (0 : Int) states __default_2)))) ” &&
  “ (1 <= ( SimpleC.stdlib.string_lib.string_length  (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states (0 : Int) (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= c) ” &&
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) = ((@Zlength Int) ((Znth (i + 1) states_2 __default_2)))) ” &&
  “ (1 <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ” &&
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states_2 (i + 1) before_data_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) before_data_2)
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ ((((@Zlength Int) ((Znth i states __default_2))) + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) = ((@Zlength Int) ((Znth (i + 1) states_2 __default_2)))) ” &&
  “ (1 <= (((@Zlength Int) ((Znth i states __default_2))) + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ” &&
  “ ((((@Zlength Int) ((Znth i states __default_2))) + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states_2 (i + 1) (before_data ++ (((@Zlength Int) ((Znth i states __default_2))) :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) i before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) i 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (AnswerPrefix text ops queries_data (0 : Int) out) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) (0 : Int) out)
  ** (charArray.undef_seg answers (0 : Int) q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) i before_data)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (AnswerPrefix text ops queries_data (0 : Int) (@List.nil Int)) ”
  &&  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  (int64Array.full queries q queries_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ ((-1) <= (c - 1)) ” &&
  “ ((c - 1) < c) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (c - 1) (Znth z queries_data (0 : Int))) ” &&
  “ (1 <= (Znth z queries_data (0 : Int))) ” &&
  “ ((Znth z queries_data (0 : Int)) <= (200000 * (Z.pow (2) (40)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out_2)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((-1) <= (((@Zlength (Int × Int)) (ops)) - 1)) ” &&
  “ ((((@Zlength (Int × Int)) (ops)) - 1) < ((@Zlength (Int × Int)) (ops))) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (((@Zlength (Int × Int)) (ops)) - 1) (Znth z queries_data (0 : Int))) ” &&
  “ (1 <= (Znth z queries_data (0 : Int))) ” &&
  “ ((Znth z queries_data (0 : Int)) <= (200000 * (Z.pow (2) (40)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (text))) ” &&
  “ (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out_2)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40))))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ (k <= ((@Zlength Int) (text))) ” &&
  “ (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < c) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (1 <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= (200000 * (Z.pow (2) (40)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out_2)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < ((@Zlength (Int × Int)) (ops))) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (1 <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= (200000 * (Z.pow (2) (40)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k <= (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < c) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) k) ” &&
  “ (1 <= k) ” &&
  “ (k <= (200000 * (Z.pow (2) (40)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out_2)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k <= (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < ((@Zlength (Int × Int)) (ops))) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) k) ”
  &&  emp
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  (charArray.seg answers (0 : Int) (z + 1) (out ++ ((Znth (k - 1) ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg answers (z + 1) q)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= q) ” &&
  “ (AnswerPrefix text ops queries_data (z + 1) out_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) (z + 1) out_2)
  ** (charArray.undef_seg answers (z + 1) q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= ((@Zlength Int) (queries_data))) ” &&
  “ (AnswerPrefix text ops queries_data (z + 1) (out ++ ((Znth (k - 1) ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)) :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z >= q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX out_2 : (List Int),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.Spec  text ops queries_data out_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.full answers q out_2)
  ** (int64Array.undef_full ( &( "before" ) ) 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z >= q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.Spec  text ops queries_data out) ”
  &&  (int64Array.undef_full ( &( "before" ) ) 40)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (out : (List Int)) (length : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (CopyPasteStates text ops states)) (PreH2 : (length = ((@Zlength Int) ((Znth c states __default))))) (PreH3 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.Spec  text ops queries_data out)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.full answers q out)
|--
  EX out_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.Spec  text ops queries_data out_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.full answers q out_2)

noncomputable def solver_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH10 : (q = ((@Zlength Int) (queries_data)))) (PreH11 : (((@Zlength Int) (lefts)) = c)) (PreH12 : (((@Zlength Int) (rights)) = c)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  ((( &( "length" ) )) # Int64 |->_)
  ** (int64Array.undef_full ( &( "before" ) ) 40)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (q <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (c >= INT_MIN)) (PreH5 : (1 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH8 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH9 : (1 <= ((@Zlength Int) (queries_data)))) (PreH10 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH12 : (Pre text ops queries_data)) (PreH13 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (q = ((@Zlength Int) (queries_data)))) (PreH15 : (((@Zlength Int) (lefts)) = c)) (PreH16 : (((@Zlength Int) (rights)) = c)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "length" ) )) # Int64 |->_)
  ** (int64Array.undef_full ( &( "before" ) ) 40)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) < INT_MAX) ”
)

noncomputable def solver_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (q <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (c >= INT_MIN)) (PreH5 : (1 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH8 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH9 : (1 <= ((@Zlength Int) (queries_data)))) (PreH10 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH12 : (Pre text ops queries_data)) (PreH13 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (q = ((@Zlength Int) (queries_data)))) (PreH15 : (((@Zlength Int) (lefts)) = c)) (PreH16 : (((@Zlength Int) (rights)) = c)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "length" ) )) # Int64 |->_)
  ** (int64Array.undef_full ( &( "before" ) ) 40)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ”

noncomputable def solver_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (q <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (c >= INT_MIN)) (PreH5 : (1 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH8 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH9 : (1 <= ((@Zlength Int) (queries_data)))) (PreH10 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH12 : (Pre text ops queries_data)) (PreH13 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (q = ((@Zlength Int) (queries_data)))) (PreH15 : (((@Zlength Int) (lefts)) = c)) (PreH16 : (((@Zlength Int) (rights)) = c)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "length" ) )) # Int64 |->_)
  ** (int64Array.undef_full ( &( "before" ) ) 40)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) < INT_MAX) ”

noncomputable def solver_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH10 : (q = ((@Zlength Int) (queries_data)))) (PreH11 : (((@Zlength Int) (lefts)) = c)) (PreH12 : (((@Zlength Int) (rights)) = c)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  (int64Array.undef_full ( &( "before" ) ) 40)
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) < INT_MAX) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int))))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.undef_full ( &( "before" ) ) 40)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_1_pure (programVariables := programVariables) -> solver_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) i before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) i 40)
|--
  “ (i < c) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= c) ” &&
  “ (length = ((@Zlength Int) ((Znth i states __default_2)))) ” &&
  “ (1 <= length) ” &&
  “ (length <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states i before_data) ”
  &&  (((( &( "before" ) ) + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) i before_data)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (i < c) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= c) ” &&
  “ (length = ((@Zlength Int) ((Znth i states __default_2)))) ” &&
  “ (1 <= length) ” &&
  “ (length <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states i before_data) ”
  &&  (((r + (i * sizeof(INT64)))) # Int64 |-> ((Znth i rights (0 : Int))))
  ** (int64Array.missing_i r i (0 : Int) c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)
|--
  “ (i < c) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= c) ” &&
  “ (length = ((@Zlength Int) ((Znth i states __default_2)))) ” &&
  “ (1 <= length) ” &&
  “ (length <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states i before_data) ”
  &&  (((l + (i * sizeof(INT64)))) # Int64 |-> ((Znth i lefts (0 : Int))))
  ** (int64Array.missing_i l i (0 : Int) c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full queries q queries_data)
  ** (charArray.undef_full answers q)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (z < q) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states c before_data) ” &&
  “ (length = ((@Zlength Int) ((Znth c states __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= q) ” &&
  “ (AnswerPrefix text ops queries_data z out) ”
  &&  (((queries + (z * sizeof(INT64)))) # Int64 |-> ((Znth z queries_data (0 : Int))))
  ** (int64Array.missing_i queries z (0 : Int) q queries_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (i >= (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states c before_data) ” &&
  “ (length = ((@Zlength Int) ((Znth c states __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out) ” &&
  “ ((-1) <= i) ” &&
  “ (i < c) ” &&
  “ (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k) ” &&
  “ (1 <= k) ” &&
  “ (k <= (200000 * (Z.pow (2) (40)))) ”
  &&  (((( &( "before" ) ) + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) before_data (0 : Int))))
  ** (int64Array.missing_i ( &( "before" ) ) i (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (k > (Znth (i - (0 : Int)) before_data (0 : Int))) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states c before_data) ” &&
  “ (length = ((@Zlength Int) ((Znth c states __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out) ” &&
  “ ((-1) <= i) ” &&
  “ (i < c) ” &&
  “ (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k) ” &&
  “ (1 <= k) ” &&
  “ (k <= (200000 * (Z.pow (2) (40)))) ”
  &&  (((l + (i * sizeof(INT64)))) # Int64 |-> ((Znth i lefts (0 : Int))))
  ** (int64Array.missing_i l i (0 : Int) c lefts)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (int64Array.full l c lefts)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (k > (Znth (i - (0 : Int)) before_data (0 : Int))) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states c before_data) ” &&
  “ (length = ((@Zlength Int) ((Znth c states __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out) ” &&
  “ ((-1) <= i) ” &&
  “ (i < c) ” &&
  “ (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k) ” &&
  “ (1 <= k) ” &&
  “ (k <= (200000 * (Z.pow (2) (40)))) ”
  &&  (((( &( "before" ) ) + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) before_data (0 : Int))))
  ** (int64Array.missing_i ( &( "before" ) ) i (0 : Int) c before_data)
  ** (int64Array.full l c lefts)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (charArray.undef_seg answers z q)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states c before_data) ” &&
  “ (length = ((@Zlength Int) ((Znth c states __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (text))) ” &&
  “ (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int))) ”
  &&  (((answers + (z * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg answers (z + 1) q)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (int64Array.full l c lefts)
  ** (int64Array.full r c rights)
  ** (int64Array.full queries q queries_data)
  ** (charArray.seg answers (0 : Int) z out)
  ** (int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (int64Array.undef_seg ( &( "before" ) ) c 40)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal
