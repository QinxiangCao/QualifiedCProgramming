import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P002_1747A_two_groups_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def llabs_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ (x ≠ (-9223372036854775808)) ”

noncomputable def llabs_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : ((-100000000000000) <= x)) (PreH2 : (x <= 100000000000000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def llabs_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
)

noncomputable def llabs_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)) ,
  ((-x) = (Z.abs (x)))

noncomputable def llabs_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
)

noncomputable def llabs_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100000000000000) <= x)) (PreH3 : (x <= 100000000000000)) ,
  (x = (Z.abs (x)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-1000000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  ((( &( "sum" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-1000000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "sum" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum_2 + (Znth i input (0 : Int)))))
  ** (int64Array.undef_seg a n 100005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum_2 + (Znth i input (0 : Int)))))
  ** (int64Array.undef_seg a n 100005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** (int64Array.undef_seg a n 100005)
|--
  “ ((sum_2 + (Znth i input (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (sum_2 + (Znth i input (0 : Int)))) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-1000000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (input))))) ” &&
  “ (((-1000000000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (1000000000 * (0 : Int))) ”
  &&  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-1000000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (input))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-1000000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (input)))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((sum_2 + (Znth i input (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (input))))) ” &&
  “ (((-1000000000) * (i + 1)) <= (sum_2 + (Znth i input (0 : Int)))) ” &&
  “ ((sum_2 + (Znth i input (0 : Int))) <= (1000000000 * (i + 1))) ”
  &&  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  TT && emp 
|--
  “ (((-1000000000) * (i + 1)) <= (sum_2 + (Znth i input (0 : Int)))) ” &&
  “ ((sum_2 + (Znth i input (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (input))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  (((-1000000000) * (i + 1)) <= (sum_2 + (Znth i input (0 : Int))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  ((sum_2 + (Znth i input (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (input)))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (sum_2)))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH10 : (((-1000000000) * i) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib.Spec  input retval) ”
  &&  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (sum_2)))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH10 : (((-1000000000) * i) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib.Spec  input retval) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (sum_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (sum_2)))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (input)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH10 : (((-1000000000) * i) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib.Spec  input retval)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input))))) ” &&
  “ (((-1000000000) * i) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * i)) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i input (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n input)
  ** (int64Array.undef_seg a n 100005)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input)))))) (PreH9 : (((-1000000000) * i) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)
|--
  “ ((-100000000000000) <= sum_2) ” &&
  “ (sum_2 <= 100000000000000) ” &&
  “ (i >= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000000) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (input))))) ” &&
  “ (((-1000000000) * i) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * i)) ”
  &&  (int64Array.full a n input)
  ** (int64Array.undef_seg a n 100005)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_llabs_safety_wit_1 : llabs_safety_wit_1 (programVariables := programVariables)
  proof_of_llabs_safety_wit_2 : llabs_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_llabs_return_wit_1 : llabs_return_wit_1 (programVariables := programVariables)
  proof_of_llabs_return_wit_2 : llabs_return_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_goal
