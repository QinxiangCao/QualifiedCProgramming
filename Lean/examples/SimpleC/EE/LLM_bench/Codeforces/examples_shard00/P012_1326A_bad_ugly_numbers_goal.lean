import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P012_1326A_bad_ugly_numbers_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 100001)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 100001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 100001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 100001)
|--
  “ (50 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 50) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (50))
  ** (charArray.undef_seg out 1 100001)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (charArray.seg out (0 : Int) (i + 1) (chars ++ (51 :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) 100001)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (charArray.seg out (0 : Int) (i + 1) (chars ++ (51 :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) 100001)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.seg out (0 : Int) i chars)
  ** (charArray.undef_seg out i 100001)
|--
  “ (51 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 51) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.seg out (0 : Int) i chars)
  ** (charArray.undef_seg out i 100001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (50))
  ** (charArray.undef_seg out 1 100001)
|--
  EX chars : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (chars)) = 1) ” &&
  “ ((Znth (0 : Int) chars (0 : Int)) = 50) ” &&
  “ forall (k : Int), (((1 <= k) ∧ (k < 1)) -> ((Znth k chars (0 : Int)) = 51)) ”
  &&  (charArray.seg out (0 : Int) 1 chars)
  ** (charArray.undef_seg out 1 100001)
) ∨
(
forall (n : Int) (out : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (50))
|--
  EX chars : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (chars)) = 1) ” &&
  “ ((Znth (0 : Int) chars (0 : Int)) = 50) ” &&
  “ forall (k : Int), (((1 <= k) ∧ (k < 1)) -> ((Znth k chars (0 : Int)) = 51)) ”
  &&  (charArray.seg out (0 : Int) 1 chars)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (charArray.seg out (0 : Int) (i + 1) (chars ++ (51 :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) 100001)
|--
  EX chars_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (chars_2)) = (i + 1)) ” &&
  “ ((Znth (0 : Int) chars_2 (0 : Int)) = 50) ” &&
  “ forall (k : Int), (((1 <= k) ∧ (k < (i + 1))) -> ((Znth k chars_2 (0 : Int)) = 51)) ”
  &&  (charArray.seg out (0 : Int) (i + 1) chars_2)
  ** (charArray.undef_seg out (i + 1) 100001)
) ∨
(
forall (n : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  TT && emp 
|--
  “ forall (k : Int), (((1 <= k) ∧ (k < (i + 1))) -> ((Znth k (chars ++ (51 :: (@List.nil Int))) (0 : Int)) = 51)) ” &&
  “ ((Znth (0 : Int) (chars ++ (51 :: (@List.nil Int))) (0 : Int)) = 50) ” &&
  “ (((@Zlength Int) ((chars ++ (51 :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  forall (k : Int), (((1 <= k) ∧ (k < (i + 1))) -> ((Znth k (chars ++ (51 :: (@List.nil Int))) (0 : Int)) = 51))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  ((Znth (0 : Int) (chars ++ (51 :: (@List.nil Int))) (0 : Int)) = 50)

noncomputable def solver_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (((@Zlength Int) ((chars ++ (51 :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (charArray.seg out (0 : Int) (i + 1) (chars ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) 100001)
|--
  EX digits : (List Int), EX chars_2 : (List Int),
  “ (Spec n ((@Option.some (List Int)) (digits))) ” &&
  “ (((@Zlength Int) (chars_2)) = ((@Zlength Int) (digits))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength Int) (digits)))) -> ((Znth i_2 chars_2 (0 : Int)) = ((Znth i_2 digits (0 : Int)) + 48))) ” &&
  “ (n = ((@Zlength Int) (digits))) ”
  &&  (charArray.full out (((@Zlength Int) (chars_2)) + 1) (chars_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (chars_2)) + 1) 100001)
) ∨
(
forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (charArray.seg out (0 : Int) (i + 1) (chars ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) 100001)
|--
  EX digits : (List Int), EX chars_2 : (List Int),
  “ (Spec n ((@Option.some (List Int)) (digits))) ” &&
  “ (((@Zlength Int) (chars_2)) = ((@Zlength Int) (digits))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength Int) (digits)))) -> ((Znth i_2 chars_2 (0 : Int)) = ((Znth i_2 digits (0 : Int)) + 48))) ” &&
  “ (n = ((@Zlength Int) (digits))) ”
  &&  (charArray.full out (((@Zlength Int) (chars_2)) + 1) (chars_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (chars_2)) + 1) 100001)
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (charArray.undef_full out 100001)
|--
  (“ ((-1) = (-1)) ” &&
  “ (Spec n (@Option.none (List Int))) ”
  &&  (charArray.undef_full out 100001))
  ||
  (EX digits : (List Int), EX chars : (List Int),
  “ (Spec n ((@Option.some (List Int)) (digits))) ” &&
  “ (((@Zlength Int) (chars)) = ((@Zlength Int) (digits))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (digits)))) -> ((Znth i chars (0 : Int)) = ((Znth i digits (0 : Int)) + 48))) ” &&
  “ ((-1) = ((@Zlength Int) (digits))) ”
  &&  (charArray.full out (((@Zlength Int) (chars)) + 1) (chars ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (chars)) + 1) 100001))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (charArray.undef_full out 100001)
|--
  “ (n ≠ 1) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((out + ((0 : Int) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out 1 100001)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (charArray.seg out (0 : Int) i chars)
  ** (charArray.undef_seg out i 100001)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (chars)) = i) ” &&
  “ ((Znth (0 : Int) chars (0 : Int)) = 50) ” &&
  “ forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51)) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (i + 1) 100001)
  ** (charArray.seg out (0 : Int) i chars)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (chars : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (chars)) = i)) (PreH7 : ((Znth (0 : Int) chars (0 : Int)) = 50)) (PreH8 : forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51))) ,
  (charArray.seg out (0 : Int) i chars)
  ** (charArray.undef_seg out i 100001)
|--
  “ (i >= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (chars)) = i) ” &&
  “ ((Znth (0 : Int) chars (0 : Int)) = 50) ” &&
  “ forall (k : Int), (((1 <= k) ∧ (k < i)) -> ((Znth k chars (0 : Int)) = 51)) ”
  &&  (((out + (n * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i out n i 100001)
  ** (charArray.seg out (0 : Int) i chars)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_goal
