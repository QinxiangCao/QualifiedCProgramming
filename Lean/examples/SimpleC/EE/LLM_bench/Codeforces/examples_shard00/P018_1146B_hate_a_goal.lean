import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P018_1146B_hate_a_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (given_data)))) (PreH2 : (1 <= ((@Zlength Int) (given_data)))) (PreH3 : (((@Zlength Int) (given_data)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  out given_data)
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (given_data)))) (PreH2 : (1 <= ((@Zlength Int) (given_data)))) (PreH3 : (((@Zlength Int) (given_data)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ( SimpleC.stdlib.string_lib.store_string  out given_data)
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full ( &( "stripped" ) ) (k + 1) (filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stripped" ) ) (k + 1) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full ( &( "stripped" ) ) (k + 1) (filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stripped" ) ) (k + 1) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full ( &( "stripped" ) ) (k + 1) (filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stripped" ) ) (k + 1) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full ( &( "stripped" ) ) (k + 1) (filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stripped" ) ) (k + 1) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) ,
  ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) (PreH13 : ((Z.land k 1) ≠ (0 : Int))) ,
  ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((( &( "prefix" ) )) # Int |->_)
  ** ((( &( "suffix" ) )) # Int |-> ((Z.quot k 2)))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((n - (Z.quot k 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - (Z.quot k 2))) ”
) ∨
(
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((( &( "prefix" ) )) # Int |->_)
  ** ((( &( "suffix" ) )) # Int |-> ((Z.quot k 2)))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((n - (Z.quot k 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - (Z.quot k 2))) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((( &( "prefix" ) )) # Int |->_)
  ** ((( &( "suffix" ) )) # Int |-> ((Z.quot k 2)))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((n - (Z.quot k 2)) <= INT_MAX) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((( &( "prefix" ) )) # Int |->_)
  ** ((( &( "suffix" ) )) # Int |-> ((Z.quot k 2)))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((INT_MIN) <= (n - (Z.quot k 2))) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((( &( "suffix" ) )) # Int |->_)
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((k ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((( &( "suffix" ) )) # Int |->_)
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : («prefix» <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : («prefix» <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data «prefix» i)) ,
  ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : («prefix» <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : («prefix» <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : («prefix» <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data «prefix» i)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i < suffix)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : (NoAInterval given_data «prefix» n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((«prefix» + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= («prefix» + i)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i filtered (0 : Int)) ≠ (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : (NoAInterval given_data «prefix» n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= suffix)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : (NoAInterval given_data «prefix» n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i filtered (0 : Int)) = (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i filtered (0 : Int)) = (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : (i >= suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) ((@replace_Znth Int) («prefix») ((0 : Int)) ((given_data ++ ((0 : Int) :: (@List.nil Int))))))
  ** ((( &( "given" ) )) # Ptr |-> (given))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "suffix" ) )) # Int |-> (suffix))
  ** ((( &( "prefix" ) )) # Int |-> («prefix»))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth i given_data (0 : Int))) ∧ ((Znth i given_data (0 : Int)) <= 122)))) ,
  (charArray.undef_full ( &( "stripped" ) ) 100005)
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 100005)
|--
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  given_data) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  given given_data)
  ** (charArray.undef_full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
) ∨
(
forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth i given_data (0 : Int))) ∧ ((Znth i given_data (0 : Int)) <= 122)))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 100005)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  given_data) ”
  &&  (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.undef_full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth i given_data (0 : Int))) ∧ ((Znth i given_data (0 : Int)) <= 122)))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 100005)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX) ”

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth i given_data (0 : Int))) ∧ ((Znth i given_data (0 : Int)) <= 122)))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 100005)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data))) ”

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth i given_data (0 : Int))) ∧ ((Znth i given_data (0 : Int)) <= 122)))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 100005)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  given_data) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth i given_data (0 : Int))) ∧ ((Znth i given_data (0 : Int)) <= 122)))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 100005)
|--
  (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.undef_full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (given_data)))) (PreH2 : (1 <= ((@Zlength Int) (given_data)))) (PreH3 : (((@Zlength Int) (given_data)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  out given_data)
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
|--
  EX filtered : (List Int),
  “ (retval = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data (0 : Int) filtered) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) (0 : Int) filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) (0 : Int) 100005)
) ∨
(
forall (given_data : (List Int)) (given : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (given_data)))) (PreH2 : (1 <= ((@Zlength Int) (given_data)))) (PreH3 : (((@Zlength Int) (given_data)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  (charArray.full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
|--
  “ (FilteredPrefix given_data (0 : Int) (@List.nil Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (given_data)))) (PreH2 : (1 <= ((@Zlength Int) (given_data)))) (PreH3 : (((@Zlength Int) (given_data)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  (charArray.full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
|--
  “ (FilteredPrefix given_data (0 : Int) (@List.nil Int)) ”

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (given_data)))) (PreH2 : (1 <= ((@Zlength Int) (given_data)))) (PreH3 : (((@Zlength Int) (given_data)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  (charArray.full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
|--
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (given_data)))) (PreH2 : (1 <= ((@Zlength Int) (given_data)))) (PreH3 : (((@Zlength Int) (given_data)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  (charArray.full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
|--
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full ( &( "stripped" ) ) (k + 1) (filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "stripped" ) ) (k + 1) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  EX filtered_2 : (List Int),
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= (i + 1)) ” &&
  “ ((k + 1) = ((@Zlength Int) (filtered_2))) ” &&
  “ (FilteredPrefix given_data (i + 1) filtered_2) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) (k + 1) filtered_2)
  ** (charArray.undef_seg ( &( "stripped" ) ) (k + 1) 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  TT && emp 
|--
  “ (FilteredPrefix given_data (i + 1) (filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int)))) ” &&
  “ ((k + 1) = ((@Zlength Int) ((filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (FilteredPrefix given_data (i + 1) (filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  ((k + 1) = ((@Zlength Int) ((filtered ++ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= (i + 1)) ” &&
  “ (k = ((@Zlength Int) (filtered_2))) ” &&
  “ (FilteredPrefix given_data (i + 1) filtered_2) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered_2)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  TT && emp 
|--
  “ (FilteredPrefix given_data (i + 1) filtered) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (FilteredPrefix given_data (i + 1) filtered)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered_2))) ” &&
  “ (FilteredPrefix given_data n filtered_2) ” &&
  “ ((0 : Int) <= (Z.quot k 2)) ” &&
  “ (k = (2 * (Z.quot k 2))) ” &&
  “ ((n - (Z.quot k 2)) = (n - (Z.quot k 2))) ” &&
  “ ((0 : Int) <= (n - (Z.quot k 2))) ” &&
  “ ((n - (Z.quot k 2)) <= n) ” &&
  “ ((n - (Z.quot k 2)) <= (n - (Z.quot k 2))) ” &&
  “ ((n - (Z.quot k 2)) <= n) ” &&
  “ (NoAInterval given_data (n - (Z.quot k 2)) (n - (Z.quot k 2))) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered_2)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (NoAInterval given_data (n - (Z.quot k 2)) (n - (Z.quot k 2))) ” &&
  “ ((n - (Z.quot k 2)) <= n) ” &&
  “ ((n - (Z.quot k 2)) <= n) ” &&
  “ ((0 : Int) <= (n - (Z.quot k 2))) ” &&
  “ (k = (2 * (Z.quot k 2))) ” &&
  “ ((0 : Int) <= (Z.quot k 2)) ” &&
  “ (FilteredPrefix given_data n filtered) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  (NoAInterval given_data (n - (Z.quot k 2)) (n - (Z.quot k 2)))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((n - (Z.quot k 2)) <= n)

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((n - (Z.quot k 2)) <= n)

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((0 : Int) <= (n - (Z.quot k 2)))

noncomputable def solver_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  (k = (2 * (Z.quot k 2)))

noncomputable def solver_entail_wit_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.quot k 2))

noncomputable def solver_entail_wit_4_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) = (0 : Int))) ,
  (FilteredPrefix given_data n filtered)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : («prefix» <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered_2))) ” &&
  “ (FilteredPrefix given_data n filtered_2) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ («prefix» <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (NoAInterval given_data «prefix» (i + 1)) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered_2)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : («prefix» <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data «prefix» i)) ,
  TT && emp 
|--
  “ (NoAInterval given_data (n - suffix) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : («prefix» <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data «prefix» i)) ,
  (NoAInterval given_data (n - suffix) (i + 1))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : («prefix» <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered_2))) ” &&
  “ (FilteredPrefix given_data n filtered_2) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ (NoAInterval given_data «prefix» n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (MatchedSuffixPrefix filtered_2 given_data «prefix» (0 : Int)) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered_2)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : («prefix» <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data «prefix» i)) ,
  TT && emp 
|--
  “ (MatchedSuffixPrefix filtered given_data (n - suffix) (0 : Int)) ” &&
  “ (NoAInterval given_data (n - suffix) n) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : («prefix» <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data «prefix» i)) ,
  (MatchedSuffixPrefix filtered given_data (n - suffix) (0 : Int))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : («prefix» <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data «prefix» i)) ,
  (NoAInterval given_data (n - suffix) n)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i filtered (0 : Int)) = (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered_2))) ” &&
  “ (FilteredPrefix given_data n filtered_2) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ (NoAInterval given_data «prefix» n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= suffix) ” &&
  “ (MatchedSuffixPrefix filtered_2 given_data «prefix» (i + 1)) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered_2)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i filtered (0 : Int)) = (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  TT && emp 
|--
  “ (MatchedSuffixPrefix filtered given_data (n - suffix) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i filtered (0 : Int)) = (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (MatchedSuffixPrefix filtered given_data (n - suffix) (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : (i >= suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) ((@replace_Znth Int) («prefix») ((0 : Int)) ((given_data ++ ((0 : Int) :: (@List.nil Int))))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  EX result : (List Int),
  “ (1 = 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data ((@Option.some (List Int)) (result))) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (result)) + 1) (result ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (result)) + 1) 100005)
) ∨
(
forall (given_data : (List Int)) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : (i >= suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) ((@replace_Znth Int) («prefix») ((0 : Int)) ((given_data ++ ((0 : Int) :: (@List.nil Int))))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data ((@Option.some (List Int)) (result))) ”
  &&  (charArray.full out (((@Zlength Int) (result)) + 1) (result ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (result)) + 1) 100005)
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i filtered (0 : Int)) ≠ (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : (NoAInterval given_data «prefix» n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int))) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i filtered (0 : Int)) ≠ (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : (NoAInterval given_data «prefix» n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int))) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i filtered (0 : Int)) ≠ (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : (NoAInterval given_data «prefix» n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int)))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : («prefix» <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int))) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : («prefix» <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data «prefix» i)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int))) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (given_data)))) (PreH5 : (1 <= ((@Zlength Int) (given_data)))) (PreH6 : (((@Zlength Int) (given_data)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered)) (PreH12 : ((0 : Int) <= suffix)) (PreH13 : (k = (2 * suffix))) (PreH14 : («prefix» = (n - suffix))) (PreH15 : ((0 : Int) <= «prefix»)) (PreH16 : («prefix» <= n)) (PreH17 : («prefix» <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data «prefix» i)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int)))

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) (PreH13 : ((Z.land k 1) ≠ (0 : Int))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int))) ”
  &&  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
) ∨
(
forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) (PreH13 : ((Z.land k 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int))) ”
  &&  emp
)

noncomputable def solver_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) (filtered_2 : (List Int)) ,
forall (PreH1 : (k = ((@Zlength Int) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) (PreH13 : ((Z.land k 1) ≠ (0 : Int))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.Spec  given_data (@Option.none (List Int)))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  given given_data)
  ** (charArray.undef_full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  given_data) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  given_data) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX) ”
  &&  (charArray.undef_full out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  given given_data)
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (given_data)))) (PreH2 : (((@Zlength Int) (given_data)) <= 100000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  given_data)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data)))) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  out given_data)
  ** ( SimpleC.stdlib.string_lib.store_string  given given_data)
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  given_data) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  given_data) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) = ((@Zlength Int) (given_data))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (given_data)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  out given_data)
  ** (charArray.full given (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) ( SimpleC.stdlib.string_lib.c_string  (given_data)))
  ** (charArray.undef_seg out (( SimpleC.stdlib.string_lib.string_length  (given_data)) + 1) 100005)
  ** (charArray.undef_full ( &( "stripped" ) ) 100005)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= i) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data i filtered) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char |-> ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i out i (0 : Int) (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= i) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data i filtered) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char |-> ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i out i (0 : Int) (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Int) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 97) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= i) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data i filtered) ”
  &&  (((( &( "stripped" ) ) + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg ( &( "stripped" ) ) (k + 1) 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Int) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered)) (PreH12 : ((Z.land k 1) ≠ (0 : Int))) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (i >= n) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= i) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data i filtered) ” &&
  “ ((Z.land k 1) ≠ (0 : Int)) ”
  &&  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : («prefix» <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data n filtered) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ («prefix» <= i) ” &&
  “ (i <= n) ” &&
  “ (NoAInterval given_data «prefix» i) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char |-> ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i out i (0 : Int) (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : («prefix» <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((Znth i (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 97) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data n filtered) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ («prefix» <= i) ” &&
  “ (i <= n) ” &&
  “ (NoAInterval given_data «prefix» i) ”
  &&  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i < suffix)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : (NoAInterval given_data «prefix» n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (i < suffix) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data n filtered) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ (NoAInterval given_data «prefix» n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= suffix) ” &&
  “ (MatchedSuffixPrefix filtered given_data «prefix» i) ”
  &&  (((( &( "stripped" ) ) + (i * sizeof(CHAR)))) # Char |-> ((Znth i filtered (0 : Int))))
  ** (charArray.missing_i ( &( "stripped" ) ) i (0 : Int) k filtered)
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i < suffix)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : (NoAInterval given_data «prefix» n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (i < suffix) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data n filtered) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ (NoAInterval given_data «prefix» n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= suffix) ” &&
  “ (MatchedSuffixPrefix filtered given_data «prefix» i) ”
  &&  (((out + ((«prefix» + i) * sizeof(CHAR)))) # Char |-> ((Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i out («prefix» + i) (0 : Int) (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : ((Znth i filtered (0 : Int)) ≠ (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Int) (given_data)))) (PreH4 : (1 <= ((@Zlength Int) (given_data)))) (PreH5 : (((@Zlength Int) (given_data)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Int) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered)) (PreH11 : ((0 : Int) <= suffix)) (PreH12 : (k = (2 * suffix))) (PreH13 : («prefix» = (n - suffix))) (PreH14 : ((0 : Int) <= «prefix»)) (PreH15 : («prefix» <= n)) (PreH16 : (NoAInterval given_data «prefix» n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ ((Znth i filtered (0 : Int)) ≠ (Znth («prefix» + i) (given_data ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (i < suffix) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data n filtered) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ (NoAInterval given_data «prefix» n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= suffix) ” &&
  “ (MatchedSuffixPrefix filtered given_data «prefix» i) ”
  &&  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= suffix)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : (NoAInterval given_data «prefix» n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (i >= suffix) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data n filtered) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ (NoAInterval given_data «prefix» n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= suffix) ” &&
  “ (MatchedSuffixPrefix filtered given_data «prefix» i) ”
  &&  (((out + («prefix» * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i out «prefix» (0 : Int) (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (given_data : (List Int)) (given : Int) (out : Int) (filtered : (List Int)) (n : Int) (k : Int) (suffix : Int) («prefix» : Int) (i : Int) ,
forall (PreH1 : (i >= suffix)) (PreH2 : (n = ((@Zlength Int) (given_data)))) (PreH3 : (1 <= ((@Zlength Int) (given_data)))) (PreH4 : (((@Zlength Int) (given_data)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Int) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered)) (PreH10 : ((0 : Int) <= suffix)) (PreH11 : (k = (2 * suffix))) (PreH12 : («prefix» = (n - suffix))) (PreH13 : ((0 : Int) <= «prefix»)) (PreH14 : («prefix» <= n)) (PreH15 : (NoAInterval given_data «prefix» n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data «prefix» i)) ,
  (charArray.full out (((@Zlength Int) (given_data)) + 1) ((@replace_Znth Int) («prefix») ((0 : Int)) ((given_data ++ ((0 : Int) :: (@List.nil Int))))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)
  ** (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  “ (i >= suffix) ” &&
  “ (n = ((@Zlength Int) (given_data))) ” &&
  “ (1 <= ((@Zlength Int) (given_data))) ” &&
  “ (((@Zlength Int) (given_data)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (given_data)))) -> ((97 <= (Znth j given_data (0 : Int))) ∧ ((Znth j given_data (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (k = ((@Zlength Int) (filtered))) ” &&
  “ (FilteredPrefix given_data n filtered) ” &&
  “ ((0 : Int) <= suffix) ” &&
  “ (k = (2 * suffix)) ” &&
  “ («prefix» = (n - suffix)) ” &&
  “ ((0 : Int) <= «prefix») ” &&
  “ («prefix» <= n) ” &&
  “ (NoAInterval given_data «prefix» n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= suffix) ” &&
  “ (MatchedSuffixPrefix filtered given_data «prefix» i) ”
  &&  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
  ** (charArray.full out (((@Zlength Int) (given_data)) + 1) ((@replace_Znth Int) («prefix») ((0 : Int)) ((given_data ++ ((0 : Int) :: (@List.nil Int))))))
  ** (charArray.full given (((@Zlength Int) (given_data)) + 1) (given_data ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (given_data)) + 1) 100005)

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
) ∨
(
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
)

noncomputable def solver_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
) ∨
(
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
)

noncomputable def solver_which_implies_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
) ∨
(
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
)

noncomputable def solver_which_implies_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
) ∨
(
forall (filtered : (List Int)) (k : Int) ,
  (charArray.full ( &( "stripped" ) ) k filtered)
  ** (charArray.undef_seg ( &( "stripped" ) ) k 100005)
|--
  EX filtered_2 : (List Int),
  “ (k = ((@Zlength Int) (filtered_2))) ”
  &&  (charArray.undef_full ( &( "stripped" ) ) 100005)
)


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
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_2 : solver_which_implies_wit_2 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_3 : solver_which_implies_wit_3 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_4 : solver_which_implies_wit_4 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_goal
